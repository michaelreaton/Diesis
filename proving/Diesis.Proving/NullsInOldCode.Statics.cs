// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// The static fields that are read before the static constructor of their class has filled them. While one runs, .NET lets all code go on that it calls, and that sees the fields as they are: with
/// <c>static readonly Shop First = new Shop(); static readonly int[] Rates = [7, 19];</c> the constructor of the first shop finds no rates. What a call leads to is not followed: to an override, to a function that somebody has kept,
/// and from there to everything. So a field has a reason only when it is filled before the first call.
/// </summary>
internal sealed partial class NullsInOldCode
{
    /// <summary>Whether an instruction in the code of a class names a static field of the class itself, and not one of the same class with other type arguments.</summary>
    private bool IsOfThisClass(CilInstruction instruction, MethodDefinition method)
        => OwnTypeOf(CilStack.TokenOf(instruction)) == method.GetDeclaringType() && CodeTypes.IsOfItself(_assembly, CilStack.TokenOf(instruction), method.GetDeclaringType());

    /// <summary>Whether other code can run at an instruction of a static constructor: what it calls, or the static constructor of another class.</summary>
    private bool RunsOthers(CilInstruction instruction, MethodDefinition constructor) => instruction.Operation switch
    {
        ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Calli or ILOpCode.Jmp => true,
        ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld => !IsOfThisClass(instruction, constructor),
        _ => false,
    };

    private sealed partial class Walk
    {
        /// <summary>In a static constructor, other code runs, and can read static fields that are empty still.</summary>
        private void NoteEmpty(CilInstruction instruction, State state)
        {
            if (!_isStatic || _toWrite is null || state.Written.IsSupersetOf(_toWrite) || !nulls.RunsOthers(instruction, _method)) return;
            foreach (FieldDefinitionHandle field in _toWrite.Except(state.Written)) nulls.Find(field);
        }
    }
}
