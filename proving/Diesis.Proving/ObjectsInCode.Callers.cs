// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

/// <summary>What the methods are called with that only this assembly calls.</summary>
internal sealed partial class ObjectsInCode
{
    private readonly Dictionary<MethodDefinitionHandle, Births[]?> _givenByAll = [];

    /// <summary>
    /// What a method is called with by all code together, <c>this</c> first. Null when nobody can tell: others can call it as well, or it is a part of a circle of calls, or a call cannot be followed.
    /// </summary>
    public Births[]? GivenByAll(MethodDefinitionHandle method)
    {
        if (_givenByAll.TryGetValue(method, out Births[]? known)) return known;
        known = RuntimeHelpers.TryEnsureSufficientExecutionStack() ? FindGivenByAll(method)
            : Task.Factory.StartNew(() => FindGivenByAll(method), CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default).GetAwaiter().GetResult();
        _givenByAll.Add(method, known);
        return known;
    }

    private Births[]? FindGivenByAll(MethodDefinitionHandle method)
    {
        if (!Callers.IsOnlyCalledHere(method)) return null;
        Births[]? all = null;
        foreach (IGrouping<MethodDefinitionHandle, int> caller in Callers.Of(method))
        {
            if (IsInACircle(caller.Key, method)) return null;
            MethodObjects objects;
            try
            {
                objects = In(new CilMethod(assembly, caller.Key), GivenByAll(caller.Key));
            }
            catch (NotModeledException)
            {
                return null;
            }
            foreach (int offset in caller)
            {
                // Control does not come to the others.
                if (!objects.Calls.TryGetValue(offset, out Births[]? given)) continue;
                all = all is null ? [.. given] : [.. all.Zip(given, static (a, b) => a.Union(b))];
            }
        }
        // In the code of a generic caller its type parameters stand for themselves. They are not those of the method.
        return all is null ? null : [.. all.Select(static a => a.All(IsToldAnywhere) ? a : [.. a.Select(static o => IsToldAnywhere(o) ? o : Birth.Elsewhere(null))])];
    }

    private CallersInCode Callers => field ??= new CallersInCode(assembly, this);

    /// <summary>Who calls the methods of an assembly, and which of them others can call as well.</summary>
    private sealed class CallersInCode
    {
        private readonly CodeAssembly _assembly;
        private readonly ObjectsInCode _around;
        private readonly Dictionary<MethodDefinitionHandle, List<(MethodDefinitionHandle Caller, int Offset)>> _calls = [];

        /// <summary>The methods that are named in another way than by a call: a delegate is made of one, or an expression tree.</summary>
        private readonly HashSet<MethodDefinitionHandle> _named = [];

        /// <summary>All texts in the code. Reflection, and a call that is only bound at run time, finds a method by its name.</summary>
        private readonly HashSet<string> _texts = new(StringComparer.Ordinal);

        /// <summary>The own types of which others can make an object: the code names them as such, or gives them to a generic method or type of others. A container, a mock or a serializer calls their constructors.</summary>
        private readonly HashSet<TypeDefinitionHandle> _handedOut = [];

        /// <summary>The own types that stand for a type parameter of an own method or type. When that hands its type parameter on, they are handed out, too.</summary>
        private readonly HashSet<TypeDefinitionHandle> _inOwnCode = [];

        private bool _handsOnTypes;

        /// <summary>What the attributes say that tell others something. A name can be in there.</summary>
        private readonly byte[] _inAttributes;

        /// <summary>Whether another assembly of the program refers to this one, and can name what is not hidden here.</summary>
        private readonly bool _isReferredTo;

        /// <summary>Whether all code here could be read.</summary>
        private readonly bool _isRead;

        public CallersInCode(CodeAssembly assembly, ObjectsInCode around)
        {
            (_assembly, _around) = (assembly, around);
            MetadataReader metadata = assembly.Metadata;
            _isRead = ReadCode();
            _isReferredTo = assembly.Library.Program.Any(a => a.References.Contains(assembly.Name));
            foreach (EntityHandle type in Rows(TableIndex.TypeSpec)) HandOut(CilMethod.TypeAt(assembly, type, CilContext.None));
            foreach (EntityHandle one in Rows(TableIndex.MethodSpec))
            {
                MethodSpecification generic = metadata.GetMethodSpecification((MethodSpecificationHandle)one);
                HandOut(generic.DecodeSignature(assembly.Types, CilContext.None), HomeOf(generic.Method));
            }
            _inAttributes = [.. metadata.CustomAttributes.Where(a => OwnFields.TellsOthers(assembly, a)).SelectMany(a => metadata.GetBlobBytes(metadata.GetCustomAttribute(a).Value))];

            IEnumerable<EntityHandle> Rows(TableIndex table) => Enumerable.Range(1, metadata.GetTableRowCount(table)).Select(row => MetadataTokens.EntityHandle(table, row));
        }

        /// <summary>The calls of a method, by the one with the call.</summary>
        public IEnumerable<IGrouping<MethodDefinitionHandle, int>> Of(MethodDefinitionHandle method) => _calls.GetValueOrDefault(method, []).GroupBy(static c => c.Caller, static c => c.Offset);

        /// <summary>Whether all calls of a method are instructions of this assembly that name it.</summary>
        public bool IsOnlyCalledHere(MethodDefinitionHandle method) => _calls.ContainsKey(method) && !CanBeCalledByOthers(method);

        /// <summary>Whether nothing calls a method: no instruction here, and nobody else can name it.</summary>
        public bool IsNeverCalled(MethodDefinitionHandle method) => !_calls.ContainsKey(method) && CodeTypes.IsHidden(_assembly, method) && !CanBeCalledByOthers(method);

        private bool CanBeCalledByOthers(MethodDefinitionHandle method)
        {
            MethodDefinition declared = _assembly.Metadata.GetMethodDefinition(method);
            string name = _assembly.Metadata.GetString(declared.Name);
            if (!_isRead || method == _assembly.Main || _named.Contains(method) || (declared.Attributes & MethodAttributes.Virtual) != 0 || OwnFields.TellsOthers(_assembly, declared.GetCustomAttributes())) return true;
            if ((_isReferredTo && !CodeTypes.IsHidden(_assembly, method)) || _assembly.Library.IsNothingHidden || _assembly.Library.ReachesMethod(name)) return true;
            // .NET calls a static constructor.
            if ((declared.Attributes & MethodAttributes.RTSpecialName) != 0) return name != ".ctor" || CanBeMadeByOthers(declared.GetDeclaringType());
            bool isSetter = name.StartsWith("set_", StringComparison.Ordinal);
            // Whoever prints an object, or compares it part by part, asks for all its properties. And an expression finds an operator by the types.
            if ((declared.Attributes & MethodAttributes.SpecialName) != 0 && !isSetter) return true;
            // Whoever makes an object can also set its properties, and finds them without the first part of the name.
            return _texts.Contains(name) || IsInAttributes(name) || (isSetter && (_texts.Contains(name[4..]) || CanBeMadeByOthers(declared.GetDeclaringType())));
        }

        /// <summary>Whether a container, a serializer or a test framework can make an object of a type, and choose what it gives to the constructor.</summary>
        private bool CanBeMadeByOthers(TypeDefinitionHandle type)
        {
            TypeDefinition declared = _assembly.Metadata.GetTypeDefinition(type);
            if (_handedOut.Contains(type) || (_handsOnTypes && _inOwnCode.Contains(type)) || OwnFields.TellsOthers(_assembly, declared.GetCustomAttributes()) || IsInAttributes(_assembly.Metadata.GetString(declared.Name))) return true;
            // The framework finds a test class by its methods, and these can stand in a class above.
            for (EntityHandle at = type; !at.IsNil; at = ReplacedTest.GenericOf(_assembly, _assembly.Metadata.GetTypeDefinition((TypeDefinitionHandle)at).BaseType))
            {
                if (at.Kind != HandleKind.TypeDefinition) return !_assembly.Resolve(at).Assembly.IsPartOfDotnet;
                if (_assembly.Metadata.GetTypeDefinition((TypeDefinitionHandle)at).GetMethods().Any(m => OwnFields.TellsOthers(_assembly, _assembly.Metadata.GetMethodDefinition(m).GetCustomAttributes()))) return true;
            }
            return false;
        }

        /// <summary>Whether an attribute has a name in it as a word, in a text or as that of a type.</summary>
        private bool IsInAttributes(string name)
        {
            byte[] word = Encoding.UTF8.GetBytes(name);
            for (int next, from = 0; (next = _inAttributes.AsSpan(from).IndexOf(word)) >= 0; from += next + 1)
                if (!IsPartOfName(from + next - 1) && !IsPartOfName(from + next + word.Length)) return true;
            return false;

            bool IsPartOfName(int at) => at >= 0 && at < _inAttributes.Length && (char.IsAsciiLetterOrDigit((char)_inAttributes[at]) || _inAttributes[at] == '_');
        }

        /// <summary>Goes through all code once.</summary>
        /// <returns>Whether all of it can be read.</returns>
        private bool ReadCode()
        {
            MetadataReader metadata = _assembly.Metadata;
            // An assembly can name its own types as if they were those of another one. No compiler does so.
            if (_assembly.References.Contains(_assembly.Name) || metadata.TypeReferences.Any(r => metadata.GetTypeReference(r).ResolutionScope.Kind == HandleKind.ModuleDefinition)) return false;
            try
            {
                foreach (MethodDefinitionHandle caller in metadata.MethodDefinitions)
                {
                    int address = metadata.GetMethodDefinition(caller).RelativeVirtualAddress;
                    if (address == 0) continue;
                    foreach (CilInstruction instruction in CilCode.Read(_assembly.BodyAt(address).GetILReader(), ""))
                    {
                        if (instruction.Operation == ILOpCode.Ldstr) _texts.Add(metadata.GetUserString(MetadataTokens.UserStringHandle((int)instruction.Operand & 0xffffff)));
                        else if (instruction.Operation is ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Ldtoken) Note(caller, instruction);
                    }
                }
                return true;
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                return false;
            }
        }

        private void Note(MethodDefinitionHandle caller, CilInstruction instruction)
        {
            EntityHandle token = CilStack.TokenOf(instruction);
            if (token.Kind is HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification)
            {
                HandOutAll(CilMethod.TypeAt(_assembly, token, CilContext.None));
                return;
            }
            // A call with more arguments than the method has parameters.
            if (token.Kind == HandleKind.MemberReference && _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent is { Kind: HandleKind.MethodDefinition } counted) _named.Add((MethodDefinitionHandle)counted);
            if (token.Kind == HandleKind.FieldDefinition || (token.Kind == HandleKind.MemberReference && _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field) || !_around.IsOwn(token)) return;
            MethodDefinitionHandle[] named = [.. _around.DeclaredAt(token)];
            if (named.Length > 1)
            {
                try
                {
                    named = [_around.Called(token, CilContext.None).Handle];
                }
                catch (NotModeledException)
                {
                    _named.UnionWith(named);
                    return;
                }
            }
            foreach (MethodDefinitionHandle method in named)
            {
                if (instruction.Operation is not (ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj)) _named.Add(method);
                else if (_calls.TryGetValue(method, out List<(MethodDefinitionHandle, int)>? calls)) calls.Add((caller, instruction.Offset));
                else _calls.Add(method, [(caller, instruction.Offset)]);
            }
        }

        // ---- types that others get ------------------------------------------------------------------

        /// <summary>Notes the types that a type names for its type parameters, and those within.</summary>
        private void HandOut(CilType type)
        {
            if (type.Kind == CilTypeKind.Generic) HandOut(type.Arguments, (type.Element!.Assembly!, type.Element.Handle));
            else if (type.Element is { } element) HandOut(element);
        }

        private void HandOut(ImmutableArray<CilType> arguments, (CodeAssembly Assembly, EntityHandle Type)? home)
        {
            foreach (CilType argument in arguments) HandOut(argument);
            switch (home is { } known ? IsHarmless(known.Assembly, known.Type) : false)
            {
                case true:
                    return;
                case null:
                    foreach (CilType argument in arguments) _inOwnCode.UnionWith(OwnTypesIn(argument));
                    return;
                default:
                    foreach (CilType argument in arguments) HandOutAll(argument);
                    return;
            }
        }

        /// <summary>Notes that others can make objects of a type, and with them those that are in its fields.</summary>
        private void HandOutAll(CilType type)
        {
            _handsOnTypes |= type.Text.Contains('!');
            var open = new Stack<TypeDefinitionHandle>(OwnTypesIn(type));
            while (open.TryPop(out TypeDefinitionHandle next))
            {
                if (!_handedOut.Add(next)) continue;
                foreach (FieldDefinitionHandle field in _assembly.Metadata.GetTypeDefinition(next).GetFields())
                    foreach (TypeDefinitionHandle inside in OwnTypesIn(_assembly.Metadata.GetFieldDefinition(field).DecodeSignature(_assembly.Types, CilContext.None))) open.Push(inside);
            }
        }

        private IEnumerable<TypeDefinitionHandle> OwnTypesIn(CilType type)
        {
            if (type is { Kind: CilTypeKind.Named, Handle.Kind: HandleKind.TypeDefinition } && type.Assembly == _assembly) return [(TypeDefinitionHandle)type.Handle];
            return type.Arguments.Append(type.Element).SelectMany(t => t is null ? [] : OwnTypesIn(t));
        }

        private (CodeAssembly, EntityHandle)? HomeOf(EntityHandle method)
        {
            if (method.Kind == HandleKind.MethodDefinition) return (_assembly, _assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)method).GetDeclaringType());
            EntityHandle type = ReplacedTest.GenericOf(_assembly, _assembly.Metadata.GetMemberReference((MemberReferenceHandle)method).Parent);
            return type.IsNil || type.Kind == HandleKind.MethodDefinition ? null : (_assembly, type);
        }

        /// <summary>Whether what is given for a type parameter stays what it is there: the code makes no object of it but by <c>new T()</c>. Null for own code, which can hand it on.</summary>
        private static bool? IsHarmless(CodeAssembly from, EntityHandle type)
        {
            try
            {
                (CodeAssembly home, TypeDefinitionHandle found) = from.Resolve(type);
                if (home == from) return null;
                return home.IsPartOfDotnet ? s_harmless.Contains(home.Name) : s_asserts.Contains(home.NameOf(found));
            }
            catch (NotModeledException)
            {
                return false;
            }
        }

        private static readonly HashSet<string> s_harmless =
        [
            "System.Private.CoreLib", "System.Collections", "System.Collections.Concurrent", "System.Collections.Immutable", "System.Linq", "System.Linq.AsyncEnumerable", "System.Linq.Expressions", "System.Memory", "System.Threading",
            "System.Threading.Channels",
        ];

        private static readonly HashSet<string> s_asserts = ["Xunit.Assert", "NUnit.Framework.Assert", "Microsoft.VisualStudio.TestTools.UnitTesting.Assert"];
    }
}
