// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

/// <summary>Which methods run where a test calls one of an object.</summary>
/// <remarks>
/// A call that names a method of an interface or of a base class runs the one of the object. Where the code that is read shows that the object was made, its class is known, and so is the method. Of every other object only a
/// type is known that it has, see <see cref="ObjectsInCode"/>. Then all counts that the types below that one have in its place. A method without a body stays in the list, as it stands for one that nobody knows.
/// </remarks>
internal sealed partial class ReplacedTest
{
    /// <summary>The methods without a body that are called of an object that nobody knows.</summary>
    private readonly HashSet<CilMethod> _unknown = [];

    /// <summary>The objects that the code of the test makes.</summary>
    private readonly HashSet<Birth> _madeObjects = [];

    /// <summary>The methods of .NET and of packages that are called with an object of which not even a type is known, each with the number of its parameters.</summary>
    private readonly HashSet<(string Name, int Parameters)> _givenAsObject = [];

    /// <summary>The delegates that are called, or given to others.</summary>
    private readonly HashSet<Birth> _delegates = [];
    private readonly HashSet<Birth> _ranDelegates = [];

    private readonly HashSet<(CilMethod, Birth)> _asked = [];
    private readonly HashSet<(string, int, Birth)> _askedByName = [];

    /// <summary>When more methods of the project than these can take the place of one of .NET, the list has only that one.</summary>
    private const int MostListed = 12;

    private MethodsOfObjects Runs => field ??= _own.MethodsWith(FindProject());

    /// <summary>Begins with a test. Its object is of one of the classes, when there is one for each test.</summary>
    private void ReachTest(MethodDefinitionHandle test, TypeDefinitionHandle[] classes, int tests)
    {
        var method = new CilMethod(_own, test);
        (CilContext Context, Birth This)?[] objects = [.. classes.Select(ThisOf)];
        bool isKnown = !method.IsStatic && objects.Length == tests && objects.All(static o => o is not null) && objects.Select(o => CilContext.TextOf(o!.Value.Context.OfType)).Distinct().Count() == 1;
        if (!isKnown) Reach(test);
        else Reach(new CilMethod(_own, test, objects[0]!.Value.Context), [[.. objects.Select(static o => o!.Value.This)], .. method.Signature.ParameterTypes.Select(static _ => Birth.Unknown)]);

        // The class can inherit the test from a generic one, and says then for which types.
        (CilContext, Birth)? ThisOf(TypeDefinitionHandle type)
        {
            if (ObjectOf(type) is not { Kind: BirthKind.Made } made) return null;
            if (type == method.DeclaringType) return (CilContext.None, made);
            return TypesAbove.Of(_own, type, []).Where(a => a.Assembly == _own && a.Type == method.DeclaringType).ToArray() is [{ Arguments: { } arguments }] ? (ContextOf(arguments), made) : null;
        }
    }

    /// <summary>The assemblies of the project: those that the test refers to, those that they refer to, and the others that lie beside the test. A program can find one of these at run time.</summary>
    private List<CodeAssembly> FindProject()
    {
        var found = new List<CodeAssembly>();
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase) { _own.Name };
        for (int i = -1; i < found.Count; i++)
        {
            foreach (string name in i < 0 ? _own.References.Concat(_own.Beside) : found[i].References)
            {
                if (!_isProject(name) || !seen.Add(name)) continue;
                try
                {
                    found.Add(_own.Library.Load(name));
                }
                catch (NotModeledException)
                {
                    // There are no objects of a library that is not there.
                }
            }
        }
        return found;
    }

    /// <summary>Notes a method that runs: one of the test is followed, and one of the project is listed.</summary>
    /// <param name="method">The method.</param>
    /// <param name="given">What it is called with. Null when nobody knows.</param>
    /// <param name="from">Where the call stands.</param>
    private void Run(CilMethod method, IReadOnlyList<Births>? given, CodeAssembly from)
    {
        // What is in a field is only known where the field is.
        if (method.Assembly != from) given = given?.Select(Runs.ObjectsIn(from).WithoutFields).ToArray();
        if (method.Assembly == _own) Reach(method, given);
        else if (!_isProject(method.Assembly.Name)) return;
        // What the compiler makes of a method with `yield` has other parameters than the method.
        else foreach (CilMethod written in method.Assembly.Written(method)) Use(written, written == method ? given : null);
    }

    /// <summary>Notes what runs when a method is called of some objects.</summary>
    /// <param name="called">The method that the call names.</param>
    /// <param name="named">The same as it is to stand in the list.</param>
    /// <param name="objects">The objects.</param>
    /// <param name="given">What the method is called with. Null when nobody knows.</param>
    /// <param name="from">Where the call stands.</param>
    private void CallOn(CilMethod called, CilMethod named, Births objects, IReadOnlyList<Births>? given, CodeAssembly from)
    {
        // Null alone says that no method runs, or that the code was not understood.
        foreach (Birth one in Runs.ObjectsIn(from).WithoutFields(objects) is { IsEmpty: false } known ? known : Birth.Unknown)
        {
            if (one.Kind == BirthKind.OfDotnet) continue;
            if (given is not null) given = [[one], .. given.Skip(1)];
            if (one.Kind == BirthKind.Made)
            {
                foreach (CilMethod method in Runs.On(one.Type!, called)) Run(method, given, from);
                continue;
            }
            MethodsOfObjects.Answer answer = Runs.Below(one.Type, called);
            int count = answer.Below.Count(m => m.Assembly != _own);
            bool isOpen = count > MostListed && !_isProject(called.Assembly.Name) && called.Assembly != _own;
            // Nobody reads a list of every `ToString` of a project, or proves something about each.
            if (isOpen) Add(UseOf(called) with { Text = $"{called.Display} of an object that the test does not make, and {count} methods of the project can run there" });
            foreach (CilMethod method in answer.Named)
            {
                isOpen |= method.Address == 0 && method.Assembly != _own;
                Run(method.Equals(called) ? named : method, given, from);
            }
            if (isOpen) _unknown.Add(called);
            foreach (TypeDefinitionHandle type in answer.OwnTypes) Mention(type, [], false);
            // The one without a body stands for all that the project has.
            foreach (CilMethod method in answer.Below)
                if (!isOpen || method.Assembly == _own) Run(method, given, from);
        }
    }

    /// <summary>Notes the delegates that a call runs, or hands to code that is not followed. That does not say whether it runs them, so it counts as if it did.</summary>
    /// <param name="called">The method.</param>
    /// <param name="given">What it is called with. Null when nobody knows.</param>
    private void CallDelegates(CilMethod called, IReadOnlyList<Births>? given)
    {
        if (given is null) return;
        int ofObject = called.IsStatic ? 0 : 1;
        if (ofObject > 0 && called.Name == "Invoke" && CodeTypes.IsDelegate(called.Assembly, called.DeclaringType)) Note(given[0], null);
        if (called.Assembly == _own && called.Address != 0) return;
        // What takes an object of any type does not know that it can run it. So `Assert.Same` and a list of delegates do not count.
        ImmutableArray<CilType> declared = new CilMethod(called.Assembly, called.Handle).Signature.ParameterTypes;
        for (int i = ofObject; i < given.Count; i++)
            if (ObjectsInCode.IsDelegate(declared[i - ofObject])) Note(given[i], called.Signature.ParameterTypes[i - ofObject]);

        void Note(Births delegates, CilType? type)
        {
            foreach (Birth one in Runs.ObjectsIn(_own).WithoutFields(delegates))
            {
                // The code that makes a delegate says what it runs, and that has been noted there. Here one can come from another test.
                if (one.Method is not null) _delegates.Add(one);
                else if (one.Kind != BirthKind.Made) AddUnknown(one.Type ?? type);
            }
        }

        void AddUnknown(CilType? type)
        {
            CilType? named = type?.Element ?? type;
            Add(new CodeUse($"a delegate that the test does not make{(type is null ? "" : $", of the type {type.Text}")}", null, named is { Kind: CilTypeKind.Named, Assembly: { } home } && home.Resolve(named.Handle) is var (assembly, found) ? OwnerOf(assembly, found) : "") { IsUnread = true });
        }
    }

    /// <summary>Notes what a method with <c>[UnsafeAccessor]</c> calls. It has no code, and its first parameter has the type with the method that it names, which can be private.</summary>
    private void CallBehind(CilMethod accessor, UnsafeAccessorKind? kind, string? name)
    {
        ImmutableArray<CilType> parameters = accessor.Signature.ParameterTypes;
        bool isNew = kind == UnsafeAccessorKind.Constructor;
        CilType? type = isNew ? accessor.Signature.ReturnType : parameters.FirstOrDefault();
        if (type is { IsPlace: true, Element: { } element }) type = element;
        if (kind is null || name is null || type is not { Kind: CilTypeKind.Named or CilTypeKind.Generic }) throw new NotModeledException("a method with `UnsafeAccessor` that does not say what it calls", accessor.Display);
        (CodeAssembly home, TypeDefinitionHandle owner) = CilMethod.DefinitionOf(type, (type.Element ?? type).Assembly!);
        if (home != _own && !_isProject(home.Name)) return;
        TypeDefinition declared = home.Metadata.GetTypeDefinition(owner);
        if (kind is UnsafeAccessorKind.Field or UnsafeAccessorKind.StaticField)
        {
            if (home != _own) AddField(home, owner, name, type.Arguments, declared.GetFields().FirstOrDefault(f => home.Metadata.StringComparer.Equals(home.Metadata.GetFieldDefinition(f).Name, name)));
            return;
        }
        string called = isNew ? ".ctor" : name;
        int count = parameters.Length - (isNew ? 0 : 1);
        foreach (MethodDefinitionHandle handle in declared.GetMethods().Where(m => home.Metadata.StringComparer.Equals(home.Metadata.GetMethodDefinition(m).Name, called)))
        {
            var method = new CilMethod(home, handle, ContextOf(type.Arguments));
            if (method.Signature.ParameterTypes.Length != count) continue;
            if (method.IsOverridable) CallOn(method, method, [Birth.Elsewhere(type)], null, _own);
            else Run(method, null, _own);
        }
    }

    /// <summary>Notes the constructor that <c>new T()</c> calls.</summary>
    private void CallNew(CilType type)
    {
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return;
        (CodeAssembly home, TypeDefinitionHandle found) = CilMethod.DefinitionOf(type, (type.Element ?? type).Assembly!);
        if (home != _own && !_isProject(home.Name)) return;
        foreach (CilMethod method in CilMethod.OfType(home, found).Where(static m => m is { IsConstructor: true, IsStatic: false } && m.Signature.ParameterTypes.IsEmpty)) Run(new CilMethod(home, method.Handle, ContextOf(type.Arguments)), null, _own);
    }

    /// <summary>Whether a method of .NET runs what it finds by a name, or starts a program. Nobody can read off the code what that is.</summary>
    private static bool CanRunAnything(CilMethod called) => IsOneOf(s_runAnything, called);

    /// <summary>Whether a method of .NET reads or writes a field that it finds by a name.</summary>
    private static bool CanReadAnything(CilMethod called) => IsOneOf(s_readAnything, called);

    private static bool IsOneOf(HashSet<string> names, CilMethod called)
    {
        if (!called.Assembly.IsPartOfDotnet || called.TypeArguments.Count > 0) return false;
        string type = called.Assembly.NameOf(called.DeclaringType);
        return names.Contains(type) || names.Contains($"{type}.{called.Name}");
    }

    private static readonly HashSet<string> s_readAnything =
    [
        "System.Reflection.FieldInfo.GetRawConstantValue", "System.Reflection.FieldInfo.GetValue", "System.Reflection.FieldInfo.GetValueDirect", "System.Reflection.FieldInfo.SetValue", "System.Reflection.FieldInfo.SetValueDirect",
    ];

    private static readonly HashSet<string> s_runAnything =
    [
        // All methods of these classes: C# writes them for `dynamic`, and Visual Basic for an object without a type.
        "Microsoft.CSharp.RuntimeBinder.Binder", "Microsoft.VisualBasic.CompilerServices.LateBinding", "Microsoft.VisualBasic.CompilerServices.NewLateBinding",
        "Microsoft.VisualBasic.CompilerServices.Versioned.CallByName", "Microsoft.VisualBasic.Interaction.CallByName", "System.Activator.CreateInstance", "System.Activator.CreateInstanceFrom", "System.AppDomain.CreateInstance",
        "System.AppDomain.CreateInstanceAndUnwrap", "System.AppDomain.CreateInstanceFrom", "System.AppDomain.CreateInstanceFromAndUnwrap", "System.AppDomain.ExecuteAssembly", "System.AppDomain.ExecuteAssemblyByName",
        "System.ComponentModel.Design.Serialization.InstanceDescriptor.Invoke", "System.ComponentModel.EventDescriptor.AddEventHandler", "System.ComponentModel.EventDescriptor.RemoveEventHandler",
        "System.ComponentModel.PropertyDescriptor.CanResetValue", "System.ComponentModel.PropertyDescriptor.GetValue", "System.ComponentModel.PropertyDescriptor.ResetValue", "System.ComponentModel.PropertyDescriptor.SetValue",
        "System.ComponentModel.PropertyDescriptor.ShouldSerializeValue", "System.ComponentModel.TypeDescriptor.CreateInstance", "System.Delegate.DynamicInvoke", "System.Diagnostics.Process.Start",
        "System.Reflection.Assembly.CreateInstance", "System.Reflection.ConstructorInfo.Invoke", "System.Reflection.ConstructorInvoker.Invoke", "System.Reflection.EventInfo.AddEventHandler",
        "System.Reflection.EventInfo.RemoveEventHandler", "System.Reflection.IReflect.InvokeMember", "System.Reflection.MethodBase.Invoke", "System.Reflection.MethodInvoker.Invoke", "System.Reflection.PropertyInfo.GetValue",
        "System.Reflection.PropertyInfo.SetValue", "System.Reflection.TypeDelegator.InvokeMember", "System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor",
        "System.Runtime.CompilerServices.RuntimeHelpers.RunModuleConstructor", "System.Type.InvokeMember",
    ];

    /// <summary>
    /// Notes what a method of .NET or a package runs with its own name on an object that the test gives to it: the <c>Equals</c> of a pair asks its parts, and <c>Convert.ToString(object)</c> the object. Everything else that it calls
    /// cannot be seen here. What the object is counts as far as the type says it, or the test makes it.
    /// </summary>
    /// <param name="called">The method.</param>
    /// <param name="given">What it is called with. Null when nobody knows.</param>
    private void GiveToOthers(CilMethod called, IReadOnlyList<Births>? given)
    {
        if (called.Assembly == _own || _isProject(called.Assembly.Name)) return;
        int ofObject = called.IsStatic ? 0 : 1;
        if (ofObject > 0 && called.Name != ".ctor")
        {
            foreach (Birth one in given is null ? Birth.Unknown : Runs.ObjectsIn(_own).WithoutFields(given[0]))
                if (one.Kind != BirthKind.OfDotnet) foreach (CilMethod method in Runs.ByItself(one.Type, one.Kind == BirthKind.Made, called)) Run(method, null, _own);
        }
        (string Name, int Parameters) named = (called.Name, called.Signature.ParameterTypes.Length);
        if (!Runs.MayRunByOthers(named.Name, named.Parameters)) return;
        foreach (CilType type in called.Context.OfType.Concat(called.TypeArguments)) Give(type, false);
        if (given is null) foreach (CilType type in called.Signature.ParameterTypes) Give(type, false, true);
        // What runs on the object of the call itself is known. But it can be a pair of others.
        foreach (Birth one in given?.Take(ofObject).SelectMany(Runs.ObjectsIn(_own).WithoutFields) ?? [])
            foreach (CilType argument in one.Type?.Arguments ?? []) Give(argument, false);
        for (int i = ofObject; i < given?.Count; i++)
            foreach (Birth one in Runs.ObjectsIn(_own).WithoutFields(given[i]))
                if (one.Kind != BirthKind.OfDotnet) Give(one.Type ?? called.Signature.ParameterTypes[i - ofObject], one.Kind == BirthKind.Made, true);

        void Give(CilType? type, bool isExactly, bool isItself = false)
        {
            if (type is null || type.Is(PrimitiveTypeCode.Object) || (type.Kind == CilTypeKind.Other && type.Element is null))
            {
                _givenAsObject.Add(named);
                // Nobody knows anything of the object then, and each method of the project with the name can be its own. A method that hands a call on to one of its arguments has an argument less for that, or a null in its place as `Convert` does.
                if (isItself) GiveAny([.. Runs.ByOthers(null, false, named.Name, named.Parameters).Where(m => called.IsStatic || m.Signature.ParameterTypes.Length < named.Parameters)]);
                return;
            }
            foreach (CilType argument in type.Arguments) Give(argument, false);
            if (type is { Kind: not CilTypeKind.Generic, Element: { } element }) Give(element, false);
            else foreach (CilMethod method in Runs.ByOthers(type, isExactly, named.Name, named.Parameters)) Run(method, null, _own);
        }

        void GiveAny(IReadOnlyList<CilMethod> all)
        {
            int count = all.Count(m => m.Assembly != _own);
            if (count > MostListed) Add(UseOf(called) with { Text = $"{called.Display} for an object that the test does not make, and {count} methods of the project can run there" });
            foreach (CilMethod method in all)
                if (count <= MostListed || method.Assembly == _own) Run(method, null, _own);
        }
    }

    private void NoteMade(Births made) => _madeObjects.UnionWith(made);

    /// <summary>
    /// Lists beside a method of an unknown object what the objects have that the test makes itself. It is no more than a hint for the one who reads the list. The same for what .NET calls with the same name, where that is all that
    /// can be said.
    /// </summary>
    /// <returns>Whether anything was found that can lead to more.</returns>
    private bool FindMade()
    {
        bool hasFound = false;
        foreach (Birth made in _delegates.ToArray())
        {
            if (!_ranDelegates.Add(made)) continue;
            CilMethod runs = made.Method!;
            if (runs.Context.OfType.Concat(runs.TypeArguments).Any(static t => t.Text.Contains('!')))
            {
                // For a lambda in code for every type, the compiler keeps the delegate where nobody else can put one. Where the lambda was read, the types were known.
                if (runs.Assembly == _own && _followed.Contains(runs.Handle) && _own.IsMadeByCompiler(runs.DeclaringType)) continue;
                runs = new CilMethod(runs.Assembly, runs.Handle);
            }
            hasFound = true;
            Run(runs, null, _own);
        }
        foreach ((string name, int parameters) in _givenAsObject.ToArray())
        {
            foreach (Birth made in _madeObjects.ToArray())
            {
                if (!_askedByName.Add((name, parameters, made))) continue;
                foreach (CilMethod method in Runs.ByOthers(made.Type!, true, name, parameters))
                {
                    hasFound = true;
                    Run(method, null, _own);
                }
            }
        }
        foreach (CilMethod called in _unknown.ToArray())
        {
            foreach (Birth made in _madeObjects.ToArray())
            {
                if (!_asked.Add((called, made)) || !MethodsOfObjects.MayBeOf(made.Type!, called)) continue;
                hasFound = true;
                foreach (CilMethod method in Runs.On(made.Type!, called)) Run(method, null, _own);
            }
        }
        return hasFound;
    }
}
