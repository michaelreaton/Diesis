// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>
/// A <c>readonly</c> field changes only while a constructor runs, or so C# says. But <c>in field</c> gives a reference to it, <c>new ReadOnlySpan&lt;int&gt;(in field)</c> a span over it, and
/// <c>MemoryMarshal.GetReference</c> makes of the span a reference through which anybody can write. .NET also lets a struct in such a span compare itself where it stands. And it lets other languages call a constructor
/// for an object that is finished.
/// </summary>
internal sealed partial class StaticFields
{
    private readonly Dictionary<(CodeAssembly From, CodeAssembly Home, FieldDefinitionHandle Field), bool> _mayWrite = [];

    /// <summary>
    /// Whether somebody may write a <c>readonly</c> field all the same, when its constructor has ended: a method writes it in another way than C# allows, or hands on a reference to it, as <c>in</c> does, to where it could be
    /// written through. Every assembly of the program that can name the field is asked. The code of .NET is not: it writes to none of them.
    /// </summary>
    /// <param name="home">The assembly with the field.</param>
    /// <param name="field">The field.</param>
    public bool MayBeWritten(CodeAssembly home, FieldDefinitionHandle field)
        => (!home.IsPartOfDotnet && MayWrite(home, home, field)) || (!CodeTypes.IsHidden(home, field) && home.Library.Program.Any(from => from != home && MayWrite(from, home, field))) || MayBeMadeAgain(home, field);

    /// <summary>Whether a constructor that gives a field its value may run while others have the object, or for a static field once more.</summary>
    private static bool MayBeMadeAgain(CodeAssembly home, FieldDefinitionHandle field)
    {
        FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
        TypeDefinitionHandle type = definition.GetDeclaringType();
        bool isStatic = (definition.Attributes & FieldAttributes.Static) != 0;
        return (!home.IsPartOfDotnet && IsMadeAgainIn(home)) || home.Library.Program.Any(from => from != home && IsMadeAgainIn(from));

        bool IsMadeAgainIn(CodeAssembly from) => from.MadeAgain.Any(made => made.IsStatic == isStatic && IsOrHas(from, made.Type));

        // The constructor of a class calls those of its base classes.
        bool IsOrHas(CodeAssembly from, EntityHandle made)
        {
            CodeAssembly assembly;
            TypeDefinitionHandle at;
            try
            {
                (assembly, at) = CilMethod.DefinitionOf(CilMethod.TypeAt(from, made, CilContext.None), from);
            }
            catch (NotModeledException)
            {
                // The library that is missing can say that the type has moved to where the field is.
                return home.OwnTypeLike(from, made) == type;
            }
            while (true)
            {
                if (assembly == home && at == type) return true;
                EntityHandle below = assembly.Metadata.GetTypeDefinition(at).BaseType;
                if (isStatic || below.IsNil) return false;
                try
                {
                    (assembly, at) = CilMethod.DefinitionOf(CilMethod.TypeAt(assembly, below, CilContext.None), assembly);
                }
                catch (NotModeledException)
                {
                    return true;
                }
            }
        }
    }

    /// <summary>Whether a constructor of a class calls another one only as C# does: for its own object, and before anybody else can have that.</summary>
    /// <param name="from">The assembly with the constructor.</param>
    /// <param name="code">Its code.</param>
    /// <param name="at">Where it calls the other one.</param>
    public static bool BeginsItsObject(CodeAssembly from, List<CilInstruction> code, int at)
    {
        try
        {
            return new ArrayUses(from, null, isDeep: false).BeginsItsObject(code, at, CilStack.Of(from, code[at]).Takes - 1);
        }
        catch (BadImageFormatException)
        {
            return false;
        }
    }

    /// <summary>Whether a field is <c>string.Empty</c>. The runtime writes it itself.</summary>
    public bool IsEmptyText(CodeAssembly home, FieldDefinitionHandle field)
        => home.Name == "System.Private.CoreLib" && home.Metadata.GetFieldDefinition(field) is var definition && home.NameOf(definition.GetDeclaringType()) == "System.String" && home.Metadata.GetString(definition.Name) == "Empty"
            && !MayBeWritten(home, field);

    private bool MayWrite(CodeAssembly from, CodeAssembly home, FieldDefinitionHandle field)
    {
        if (_mayWrite.TryGetValue((from, home, field), out bool known)) return known;
        FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
        string type = home.NameOf(definition.GetDeclaringType());
        IEnumerable<EntityHandle> named = from.FieldsNamed[home.Metadata.GetString(definition.Name)].Where(IsOfType).Select(static r => (EntityHandle)r);
        if (from == home) named = named.Prepend(field);
        bool mayWrite = named.Any(token => from.WritersOfFields[token].Any(method => MayWriteIn(from, method, token, home, field)));
        _mayWrite.Add((from, home, field), mayWrite);
        return mayWrite;

        // The name is enough. To find the type itself, its assembly would have to be there.
        bool IsOfType(MemberReferenceHandle reference)
        {
            try
            {
                CilType named = CilMethod.TypeAt(from, from.Metadata.GetMemberReference(reference).Parent, CilContext.None);
                return (named.Kind == CilTypeKind.Generic ? named.Element! : named) is not { Kind: CilTypeKind.Named } one || one.Text == type;
            }
            catch (NotModeledException)
            {
                return true;
            }
        }
    }

    private static bool MayWriteIn(CodeAssembly from, MethodDefinitionHandle handle, EntityHandle token, CodeAssembly home, FieldDefinitionHandle field)
    {
        TypeDefinitionHandle type = home.Metadata.GetFieldDefinition(field).GetDeclaringType();
        try
        {
            var method = new CilMethod(from, handle);
            bool isOwn = from == home && method.DeclaringType == type;
            // A constructor and an `init` setter write to the fields of their object. A static field is none, though the same instructions can name it.
            bool writesOwn = isOwn && method.WritesReadOnlyFields && (home.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.Static) == 0;
            List<CilInstruction> code = CilCode.Read(from.BodyAt(method.Address).GetILReader(), "");
            return Enumerable.Range(0, code.Count).Any(i => code[i].Operation is ILOpCode.Ldflda or ILOpCode.Ldsflda or ILOpCode.Stfld or ILOpCode.Stsfld && CilStack.TokenOf(code[i]) == token && MayWriteAt(code, i));

            bool MayWriteAt(List<CilInstruction> code, int at) => code[at].Operation switch
            {
                ILOpCode.Stfld => !(writesOwn && new ArrayUses(from, null, isDeep: false).IsWrittenToThis(code, at)),
                // A static constructor may write to its own fields in every way: nobody has a reference that it makes when it ends. Who reads a field before that is seen by the ConstructorRun.
                ILOpCode.Stsfld => !(isOwn && IsOfThisType()),
                // This is how `_field = default` is written for a struct. Nobody gets the reference.
                ILOpCode.Ldflda when writesOwn && at + 1 < code.Count && code[at + 1].Operation == ILOpCode.Initobj && IsOfThis(code, at) && !IsEnteredWithin(code, at, at + 1) => false,
                ILOpCode.Ldsflda => !(isOwn && IsOfThisType()) && !new ArrayUses(from, null, isDeep: false).IsOnlyRead(handle, code, at, 0, Lead.Place),
                _ => !new ArrayUses(from, null, isDeep: false, mayWrite: writesOwn && IsOfThis(code, at) && IsAlone()).IsOnlyRead(handle, code, at, 0, Lead.Place),
            };

            // While nobody else has the object, nobody can see that a method changes the field that it is handed. An `init` setter works on an object that others may have.
            bool IsAlone() => method.IsConstructor && new ArrayUses(from, null, isDeep: false).KeepsItsObject(method);

            // C# lets the static constructor of `Box<string>` write to the fields of `Box<int>`, which has its own one and may have ended it.
            bool IsOfThisType()
            {
                if (!method.IsStaticConstructor) return false;
                int count = home.Metadata.GetTypeDefinition(type).GetGenericParameters().Count;
                return count == 0 || (token.Kind == HandleKind.MemberReference
                    && CilMethod.TypeAt(from, from.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent, CilContext.None).Arguments.Select(static a => a.Text).SequenceEqual(Enumerable.Range(0, count).Select(static n => $"!{n}")));
            }
        }
        // What cannot be read could do anything.
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            return true;
        }
    }

    /// <summary>Whether the object whose field an instruction takes is the one that a constructor works on, whatever way led to the instruction.</summary>
    private static bool IsOfThis(List<CilInstruction> code, int at) => at > 0 && CilStack.ArgumentOf(code[at - 1]) == 0 && !CilStack.IsStore(code[at - 1].Operation) && !IsEnteredWithin(code, at - 1, at) && HasOneThis(code);

    /// <summary>Whether <c>this</c> stays what it was when the method began, and no other method gets it without a word: <c>jmp</c> hands on all arguments.</summary>
    private static bool HasOneThis(List<CilInstruction> code) => !code.Any(static i => i.Operation == ILOpCode.Jmp || (i.Operation is ILOpCode.Starg or ILOpCode.Starg_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s && CilStack.ArgumentOf(i) == 0));

    /// <summary>Whether a way leads to one of the instructions after the first one up to the last one without coming through the first one.</summary>
    private static bool IsEnteredWithin(List<CilInstruction> code, int first, int last)
    {
        (int from, int to) = (code[first].Offset, code[last].Offset);
        for (int i = 0; i < code.Count; i++)
            if ((i < first || i > last) && ((code[i].IsBranch && code[i].Operand > from && code[i].Operand <= to) || code[i].Targets.Any(t => t > from && t <= to))) return true;
        return false;
    }
}
