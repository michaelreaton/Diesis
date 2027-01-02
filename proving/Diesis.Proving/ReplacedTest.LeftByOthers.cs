// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

internal sealed partial class ReplacedTest
{
    /// <summary>
    /// Notes the static fields of the tests in which another test can have left an object that runs something else. Who reads the code needs none of this: there an object from a field can be any of its type. But who runs the test
    /// alone sees only the one that is there then.
    /// </summary>
    private void AddWhatOthersLeave()
    {
        foreach (MethodDefinitionHandle method in _methods.Select(static m => m.Method.Handle).Distinct())
        {
            int address = Metadata.GetMethodDefinition(method).RelativeVirtualAddress;
            if (address == 0) continue;
            foreach (CilInstruction instruction in CilCode.Read(_own.BodyAt(address).GetILReader(), ""))
                if (instruction.Operation is ILOpCode.Ldsfld or ILOpCode.Ldsflda && CodeTypes.OwnFieldOf(_own, CilStack.TokenOf(instruction)) is { } field && MayBeLeftByOthers(field)) Add(UseOfLeft(field));
        }
    }

    private CodeUse UseOfLeft(FieldDefinitionHandle handle)
    {
        FieldDefinition field = Metadata.GetFieldDefinition(handle);
        TypeDefinitionHandle home = field.GetDeclaringType();
        return new CodeUse($"what another test has left in {_own.NameOf(home)}.{CodeTypes.NameOf(Metadata.GetString(field.Name))}", null, OwnerOf(_own, home)) { IsLeft = true };
    }

    private bool MayBeLeftByOthers(FieldDefinitionHandle handle)
    {
        FieldDefinition field = Metadata.GetFieldDefinition(handle);
        CilType type = field.DecodeSignature(_own.Types, CilContext.None);
        // There the compiler keeps what the code around it has made, and looks for it again.
        if (MethodsOfObjects.IsPartOfAnother(_own, field.GetDeclaringType()) && (CodeTypes.IsDelegate(type) || type.Element?.Text == "System.Runtime.CompilerServices.CallSite`1")) return false;
        CilType? made = ClassMadeAt(handle, field);
        return Runs.CanRunOther(made ?? type, made is not null);
    }

    /// <summary>
    /// The class of the object that a <c>readonly</c> field always has, when the code shows it: <c>new</c> stands at the field, and gives the constructor nothing but data. A delegate is for a method that belongs to no object that holds
    /// something. Otherwise null.
    /// </summary>
    private CilType? ClassMadeAt(FieldDefinitionHandle handle, FieldDefinition field)
    {
        if ((field.Attributes & FieldAttributes.InitOnly) == 0 || CilMethod.StaticConstructorOf(_own, field.GetDeclaringType()) is not { IsNil: false } first) return null;
        MethodBodyBlock body = _own.BodyAt(Metadata.GetMethodDefinition(first).RelativeVirtualAddress);
        List<CilInstruction> code = CilCode.Read(body.GetILReader(), "");
        int[] places = [.. Enumerable.Range(0, code.Count).Where(i => code[i].Operation is ILOpCode.Stsfld or ILOpCode.Ldsflda && CodeTypes.OwnFieldOf(_own, CilStack.TokenOf(code[i])) == handle)];
        if (places is not [var at] || code[at].Operation != ILOpCode.Stsfld) return null;

        HashSet<int> targets = KeptDelegates.TargetsIn(body, code);
        // Back to what has made the object. This many others lie on it, while an initializer fills it.
        long above = 0;
        while (true)
        {
            if (at == 0 || targets.Contains(code[at].Offset)) return null;
            (int takes, int puts) = CilStack.Of(_own, code[--at]);
            if (puts <= above) above += takes - puts;
            else if (code[at].Operation == ILOpCode.Dup) above = Math.Max(above - 1, 0);
            else break;
        }
        if (code[at].Operation != ILOpCode.Newobj) return null;
        CilMethod made = CilMethod.Resolve(_own, CilStack.TokenOf(code[at]), CilContext.None);
        if (CodeTypes.IsDelegate(made.Assembly, made.DeclaringType) ? !IsForNoObject() : !made.Signature.ParameterTypes.All(p => Runs.HoldsNothing(p) || Runs.IsData(p))) return null;
        return TypeOf(CilStack.TokenOf(code[at]));

        // The compiler has one object for all lambdas that take nothing from the code around them.
        bool IsForNoObject() => at >= 2 && code[at - 1].Operation == ILOpCode.Ldftn && !targets.Contains(code[at].Offset) && !targets.Contains(code[at - 1].Offset)
            && (code[at - 2].Operation == ILOpCode.Ldnull || (code[at - 2].Operation == ILOpCode.Ldsfld && CodeTypes.OwnFieldOf(_own, CilStack.TokenOf(code[at - 2])) is { } one && MethodsOfObjects.IsPartOfAnother(_own, Metadata.GetFieldDefinition(one).GetDeclaringType())));

        CilType TypeOf(EntityHandle constructor) => CilMethod.TypeAt(_own, constructor.Kind == HandleKind.MemberReference ? Metadata.GetMemberReference((MemberReferenceHandle)constructor).Parent
            : Metadata.GetMethodDefinition((MethodDefinitionHandle)constructor).GetDeclaringType(), CilContext.None);
    }
}
