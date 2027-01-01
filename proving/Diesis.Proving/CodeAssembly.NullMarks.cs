// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <remarks>
/// What C# says about null, as the compiled file has it: 1 for never, 2 for a type with <c>?</c>, and 0 for code that says nothing. The mark stands at the field or parameter, or once for all in its
/// type or in one around that. Of an array or a generic type with several marks the first is that of the whole. An attribute can allow null for a type without the <c>?</c>. That counts like a <c>?</c>.
/// </remarks>
internal sealed partial class CodeAssembly
{
    private const string AllowNull = "System.Diagnostics.CodeAnalysis.AllowNullAttribute", MaybeNull = "System.Diagnostics.CodeAnalysis.MaybeNullAttribute";

    /// <summary>What C# says about null in a field.</summary>
    public int NullMarkOf(FieldDefinitionHandle field) => SaidOfNull(field) is var said && said == 0 && FieldsThatAreNull.Contains(field) ? 2 : said;

    /// <summary>The same without a look at what the code does.</summary>
    public int SaidOfNull(FieldDefinitionHandle field)
    {
        FieldDefinition definition = Metadata.GetFieldDefinition(field);
        CustomAttributeHandleCollection attributes = definition.GetCustomAttributes();
        // What is read or written there may be null all the same. For a field that the compiler makes, it writes that elsewhere.
        if (HasAttribute(attributes, MaybeNull) || HasAttribute(attributes, AllowNull) || MayBeNullBehind(definition, field)) return 2;
        return MarkIn(attributes, "System.Runtime.CompilerServices.NullableAttribute") ?? MarkAround(definition.GetDeclaringType(), IsSeen((int)(definition.Attributes & FieldAttributes.FieldAccessMask)));
    }

    /// <summary>Those of which <see cref="NullsInOldCode"/> finds that they are null at some time.</summary>
    private HashSet<FieldDefinitionHandle> FieldsThatAreNull => field ??= NullsInOldCode.FieldsOf(this);

    /// <summary>What the code of the assembly says about null.</summary>
    public NullsInOldCode Nulls => field ??= new NullsInOldCode(this);

    /// <summary>The field of this assembly that a method gives, when it is the getter of a property that does nothing else.</summary>
    public FieldDefinitionHandle? FieldGivenBy(MethodDefinitionHandle handle)
    {
        MethodDefinition method = Metadata.GetMethodDefinition(handle);
        if (method.RelativeVirtualAddress == 0 || !Metadata.GetString(method.Name).StartsWith("get_", StringComparison.Ordinal)) return null;
        FieldDefinitionHandle? given = null;
        foreach (CilInstruction instruction in CilCode.Read(BodyAt(method.RelativeVirtualAddress).GetILReader(), ""))
        {
            if (instruction.Operation != ILOpCode.Ldfld) continue;
            if (given is not null) return null;
            given = CodeTypes.OwnFieldOf(this, CilStack.TokenOf(instruction));
        }
        return given is { } own && OnlyGives(method, own) ? own : null;
    }

    /// <summary>The same for what a property gives. The mark is at the result of its getter, or null is allowed at the value of its setter.</summary>
    public int SaidOfNull(MethodDefinitionHandle getter)
    {
        MethodDefinition method = Metadata.GetMethodDefinition(getter);
        // Whoever fills the property may give back the null that it was given.
        foreach (PropertyAccessors accessors in Metadata.GetTypeDefinition(method.GetDeclaringType()).GetProperties().Select(p => Metadata.GetPropertyDefinition(p).GetAccessors()))
            if (accessors.Getter == getter && !accessors.Setter.IsNil && TakesNull(Metadata.GetMethodDefinition(accessors.Setter))) return 2;
        if (AttributesOf(method, 0) is { } said)
        {
            if (HasAttribute(said, MaybeNull)) return 2;
            if (MarkIn(said, "System.Runtime.CompilerServices.NullableAttribute") is { } own) return own;
        }
        return MarkAround(method);
    }

    /// <summary>The same for a parameter. With <c>[AllowNull]</c>, callers may give null although the type has no <c>?</c>.</summary>
    public int NullMarkOf(Parameter parameter, MethodDefinition method)
        => HasAttribute(parameter.GetCustomAttributes(), AllowNull) ? 2 : MarkIn(parameter.GetCustomAttributes(), "System.Runtime.CompilerServices.NullableAttribute") ?? MarkAround(method);

    /// <summary>
    /// Whether null can come into a field that the compiler has made, although the type has no <c>?</c>: the field of a property, or the one in which a class keeps a parameter that stands behind its
    /// name. The attributes that allow null are at the accessors, or at the parameter.
    /// </summary>
    private bool MayBeNullBehind(FieldDefinition field, FieldDefinitionHandle handle)
    {
        string name = Metadata.GetString(field.Name);
        TypeDefinition type = Metadata.GetTypeDefinition(field.GetDeclaringType());
        if (name.Length > 3 && name[0] == '<' && name.EndsWith(">P", StringComparison.Ordinal))
        {
            foreach (MethodDefinition constructor in type.GetMethods().Select(Metadata.GetMethodDefinition).Where(m => Metadata.GetString(m.Name) == ".ctor"))
                foreach (Parameter parameter in constructor.GetParameters().Select(Metadata.GetParameter))
                    if (Metadata.GetString(parameter.Name) == name[1..^2] && HasAttribute(parameter.GetCustomAttributes(), AllowNull)) return true;
            return false;
        }
        const string behind = ">k__BackingField";
        if (name[0] != '<' || !name.EndsWith(behind, StringComparison.Ordinal)) return false;
        foreach (PropertyDefinition property in type.GetProperties().Select(Metadata.GetPropertyDefinition))
        {
            if (Metadata.GetString(property.Name) != name[1..^behind.Length]) continue;
            PropertyAccessors accessors = property.GetAccessors();
            if (!accessors.Getter.IsNil)
            {
                MethodDefinition getter = Metadata.GetMethodDefinition(accessors.Getter);
                if (AttributesOf(getter, 0) is { } given && HasAttribute(given, MaybeNull)) return true;
                // With the word `field`, a getter can have an answer for null. Then C# lets the field begin with null, and says so nowhere.
                if (!OnlyGives(getter, handle)) return true;
            }
            if (!accessors.Setter.IsNil)
            {
                MethodDefinition setter = Metadata.GetMethodDefinition(accessors.Setter);
                // With [AllowNull], what somebody has written puts something else in the place of null, or C# warns. But it does not warn where #nullable is switched off, which can be for a few lines of the setter,
                // and the compiled file does not say so. A way that puts nothing there, or what was there before, leaves the null with which the field begins, and C# never says anything about that.
                if (TakesNull(setter) || !AlwaysPuts(setter, handle)) return true;
            }
        }
        return false;
    }

    /// <summary>Whether <c>[AllowNull]</c> stands at the value of a setter, where C# writes it for the property.</summary>
    private bool TakesNull(MethodDefinition setter)
        => AttributesOf(setter, setter.GetParameters().Select(Metadata.GetParameter).Max(static p => (int?)p.SequenceNumber) ?? 0) is { } taken && HasAttribute(taken, AllowNull);

    /// <summary>Whether a getter gives what is in its field, and does nothing else.</summary>
    private bool OnlyGives(MethodDefinition getter, FieldDefinitionHandle field)
    {
        if (getter.RelativeVirtualAddress == 0) return false;
        try
        {
            int reads = 0;
            foreach (CilInstruction instruction in CilCode.Read(BodyAt(getter.RelativeVirtualAddress).GetILReader(), ""))
            {
                switch (instruction.Operation)
                {
                    case ILOpCode.Nop or ILOpCode.Ldarg_0 or ILOpCode.Stloc_0 or ILOpCode.Ldloc_0 or ILOpCode.Br_s or ILOpCode.Ret:
                        break;
                    case ILOpCode.Ldfld or ILOpCode.Ldsfld when CodeTypes.FieldOf(this, CilStack.TokenOf(instruction)) == (this, field):
                        reads++;
                        break;
                    default:
                        return false;
                }
            }
            return reads == 1;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>
    /// Whether each way through a setter to its end puts something into the field, and nothing that the object had before. For C#, all that an object has counts as filled, although the setter may be called in
    /// a constructor before that is so: <c>field = value ?? field</c>. So up to there the object may only be the one whose field is written, or give a number.
    /// </summary>
    private bool AlwaysPuts(MethodDefinition setter, FieldDefinitionHandle field)
    {
        if (setter.RelativeVirtualAddress == 0) return false;
        bool isStatic = (setter.Attributes & MethodAttributes.Static) != 0;
        try
        {
            MethodBodyBlock body = BodyAt(setter.RelativeVirtualAddress);
            if (body.ExceptionRegions.Length > 0) return false;
            Dictionary<int, CilInstruction> code = CilCode.Read(body.GetILReader(), "").ToDictionary(static i => i.Offset);
            var seen = new HashSet<(int, bool)>();
            var open = new Stack<(int At, bool IsLoaded)>([(0, isStatic)]);
            while (open.TryPop(out (int At, bool IsLoaded) way))
            {
                if (!seen.Add(way)) continue;
                (int at, bool isLoaded) = way;
                if (!code.TryGetValue(at, out CilInstruction instruction)) return false;
                switch (instruction.Operation)
                {
                    case ILOpCode.Ret or ILOpCode.Jmp:
                        return false;
                    case ILOpCode.Stfld or ILOpCode.Stsfld when CodeTypes.FieldOf(this, CilStack.TokenOf(instruction)) == (this, field):
                        continue;
                    case ILOpCode.Ldarg_0 or ILOpCode.Ldarg_s or ILOpCode.Ldarg or ILOpCode.Ldarga_s or ILOpCode.Ldarga when !isStatic && (instruction.Operation == ILOpCode.Ldarg_0 || instruction.Operand == 0):
                        if (code.TryGetValue(instruction.Next, out CilInstruction next) && next.Operation == ILOpCode.Ldfld && IsNumber(CilStack.TokenOf(next))) break;
                        if (isLoaded) return false;
                        isLoaded = true;
                        break;
                    // What is static can be had without the object, by any method.
                    case ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Calli or ILOpCode.Newobj when isStatic:
                        return false;
                }
                if (instruction.FallsThrough) open.Push((instruction.Next, isLoaded));
                if (instruction.IsBranch) open.Push(((int)instruction.Operand, isLoaded));
                foreach (int target in instruction.Targets ?? []) open.Push((target, isLoaded));
            }
            return true;
        }
        catch (NotModeledException)
        {
            return false;
        }

        bool IsNumber(EntityHandle token)
        {
            (CodeAssembly assembly, FieldDefinitionHandle read) = CodeTypes.FieldOf(this, token);
            BlobReader signature = assembly.Metadata.GetBlobReader(assembly.Metadata.GetFieldDefinition(read).Signature);
            return signature.ReadSignatureHeader().Kind == SignatureKind.Field && signature.ReadSignatureTypeCode() is >= SignatureTypeCode.Boolean and <= SignatureTypeCode.Double;
        }
    }

    /// <summary>The attributes of a parameter of a method, or of its result, which is number 0. Null when there is nothing about it.</summary>
    private CustomAttributeHandleCollection? AttributesOf(MethodDefinition method, int number)
    {
        foreach (ParameterHandle handle in method.GetParameters())
            if (Metadata.GetParameter(handle) is var parameter && parameter.SequenceNumber == number) return parameter.GetCustomAttributes();
        return null;
    }

    /// <summary>What C# says about null for the parameters of a method that have no mark of their own.</summary>
    public int SaidOfNull(MethodDefinition method) => MarkAround(method);

    private int MarkAround(MethodDefinition method)
        => MarkIn(method.GetCustomAttributes(), "System.Runtime.CompilerServices.NullableContextAttribute") ?? MarkAround(method.GetDeclaringType(), IsSeen((int)(method.Attributes & MethodAttributes.MemberAccessMask)));

    /// <summary>What a type, or one around it, says for everything in it that has no mark of its own.</summary>
    /// <param name="type">The type.</param>
    /// <param name="isSeen">Whether the file would have a mark at the field or method if it needed one.</param>
    private int MarkAround(TypeDefinitionHandle type, bool isSeen)
    {
        for (; !type.IsNil; type = Metadata.GetTypeDefinition(type).GetDeclaringType())
        {
            if (MarkIn(Metadata.GetTypeDefinition(type).GetCustomAttributes(), "System.Runtime.CompilerServices.NullableContextAttribute") is { } all) return all == 1 && !isSeen ? 0 : all;
            isSeen &= (Metadata.GetTypeDefinition(type).Attributes & TypeAttributes.VisibilityMask) switch
            {
                TypeAttributes.Public or TypeAttributes.NotPublic => true,
                TypeAttributes.NestedPublic => IsSeen((int)FieldAttributes.Public),
                TypeAttributes.NestedFamily => IsSeen((int)FieldAttributes.Family),
                TypeAttributes.NestedFamORAssem => IsSeen((int)FieldAttributes.FamORAssem),
                TypeAttributes.NestedAssembly => IsSeen((int)FieldAttributes.Assembly),
                TypeAttributes.NestedFamANDAssem => IsSeen((int)FieldAttributes.FamANDAssem),
                _ => IsSeen((int)FieldAttributes.Private),
            };
        }
        return 0;
    }

    /// <summary>
    /// Whether the compiler writes the marks of something with this access. An assembly can leave them out where no other assembly can look, as those of .NET do, and has a mark of its own that says so. Then
    /// "never" further out does not speak about it.
    /// </summary>
    /// <param name="access">The access, which has the same numbers for fields and methods.</param>
    private bool IsSeen(int access)
    {
        _marksOnlyWhatIsPublic ??= PublicMarks();
        return _marksOnlyWhatIsPublic == 0 || (FieldAttributes)access is FieldAttributes.Public or FieldAttributes.Family or FieldAttributes.FamORAssem
            || (_marksOnlyWhatIsPublic == 2 && (FieldAttributes)access is FieldAttributes.Assembly or FieldAttributes.FamANDAssem);
    }

    /// <summary>0 when the file has all marks, 1 when it has only those of what is public, and 2 when it has those of what is internal, too.</summary>
    private int? _marksOnlyWhatIsPublic;

    private int PublicMarks()
    {
        foreach (CustomAttributeHandle handle in Metadata.GetModuleDefinition().GetCustomAttributes())
        {
            CustomAttribute attribute = Metadata.GetCustomAttribute(handle);
            if (AttributeName(attribute.Constructor) != "System.Runtime.CompilerServices.NullablePublicOnlyAttribute") continue;
            BlobReader value = Metadata.GetBlobReader(attribute.Value);
            return value.Length >= 3 && value.ReadUInt16() == 1 && value.ReadByte() == 1 ? 2 : 1;
        }
        return 0;
    }

    private int? MarkIn(CustomAttributeHandleCollection attributes, string name)
    {
        foreach (CustomAttributeHandle handle in attributes)
        {
            CustomAttribute attribute = Metadata.GetCustomAttribute(handle);
            if (AttributeName(attribute.Constructor) != name) continue;
            // Two bytes that every attribute begins with, then one mark, or four bytes with their number and the marks, then the number of named arguments in two bytes.
            BlobReader value = Metadata.GetBlobReader(attribute.Value);
            if (value.Length < 5 || value.ReadUInt16() != 1) return 0;
            if (value.Length > 5 && (value.Length < 9 || value.ReadInt32() < 1)) return 0;
            return value.ReadByte() is var mark and <= 2 ? mark : 0;
        }
        return null;
    }
}
