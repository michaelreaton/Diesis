// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>For which types a generic method has a model: one for all classes at once, and one for each struct that somebody names.</summary>
/// <remarks>
/// .NET itself makes this difference. It writes the code of a method once for all classes, and anew for each struct. A struct has a size, and its fields lie in the variables themselves, so a model for every struct at once would know neither
/// what a write to an array changes nor how many cells it has.
/// </remarks>
internal static class TypeChoices
{
    /// <summary>Structs that a type parameter gets when it can have no class and the assembly itself puts nothing there: the usual numbers, one with several fields, one of an enum, and one that is generic.</summary>
    private static readonly string[] Usual = ["bool", "byte", "char", "int", "long", "double", "System.Guid", "System.DateTime", "System.DayOfWeek", "System.ValueTuple`2"];

    /// <summary>The method for every choice of types that a count asks for.</summary>
    /// <param name="method">The method as the file has it.</param>
    /// <param name="withOwnStructs">Whether also every struct counts that the assembly itself puts in the place of a type parameter that can have a class.</param>
    /// <returns>With no parameter for which only a struct can stand, this is one method, for any class. Nothing when no struct is found that can stand there.</returns>
    public static IReadOnlyList<CilMethod> Of(CilMethod method, bool withOwnStructs = false)
    {
        if (!method.IsOpen) return [method];
        CodeAssembly assembly = method.Assembly;
        GenericParameter[] parameters = [.. AnyClass.ParametersIn(method).Select(static p => p.Parameter)];
        bool[] canBeClass = [.. parameters.Select(p => AnyClass.CanBeClass(assembly, p))];
        CilType[][] used = UsesOf(assembly.Uses);
        var all = new List<CilMethod>();
        if (!canBeClass.Contains(false)) all.Add(AnyClass.Of(method, new CilType?[parameters.Length]));
        else
        {
            // What is asked of a struct can name another type parameter, as in `where P : struct, IPolicy<K>`. Then the types belong together.
            bool belongTogether = parameters.Where((_, i) => !canBeClass[i]).Any(p => NamesOther(assembly, p));
            foreach (CilType[] types in used.Concat(UsesOf(assembly.OpenUses))) all.Add(AnyClass.Of(method, [.. types.Select((t, i) => canBeClass[i] && !belongTogether ? null : t)]));
            if (all.Count == 0)
            {
                foreach (CilType one in Usual.Select(name => Named(assembly, name)).Concat(OwnStructs(assembly)))
                {
                    CilType?[] types = [.. canBeClass.Select(c => c ? null : one)];
                    if (Fit(method, parameters, types)) all.Add(AnyClass.Of(method, types));
                    // Of its own structs a few are enough.
                    if (all.Count >= Usual.Length) break;
                }
            }
        }
        if (withOwnStructs) all.AddRange(used.Select(types => AnyClass.Of(method, [.. types.Select(static t => CodeTypes.IsStruct(t) ? t : null)])));
        return [.. all.Select(static m => AnyClass.Shared(m).Method).Distinct()];

        CilType[][] UsesOf(CodeUses uses)
            => [.. uses.Generic.Where(u => u.Handle == method.Handle && !GrowingTypes.IsTooLong(u)).Select(static u => (CilType[])[.. u.Context.OfType, .. u.TypeArguments]).Where(t => t.Length == parameters.Length)];
    }

    private static bool NamesOther(CodeAssembly assembly, GenericParameter parameter)
    {
        foreach (GenericParameterConstraintHandle handle in parameter.GetConstraints())
        {
            EntityHandle asked = assembly.Metadata.GetGenericParameterConstraint(handle).Type;
            if (asked.Kind == HandleKind.TypeSpecification && HasParameter(CilMethod.TypeAt(assembly, asked, CilContext.None))) return true;
        }
        return false;

        // `where T : struct, INumber<T>` names only the parameter itself.
        bool HasParameter(CilType type)
            => type.Kind == CilTypeKind.Other && type.Element is null && type.Text.StartsWith(AnyClass.Mark) ? type.Text != (parameter.Parent.Kind == HandleKind.MethodDefinition ? "!!" : "!") + parameter.Index
                : type.Arguments.Any(HasParameter) || (type.Element is { } element && HasParameter(element));
    }

    private static CilType Named(CodeAssembly assembly, string name)
    {
        CodeAssembly core = assembly.Library.Load("System.Private.CoreLib");
        if (!name.Contains('.', System.StringComparison.Ordinal))
            return core.Types.GetPrimitiveType(name switch { "bool" => PrimitiveTypeCode.Boolean, "byte" => PrimitiveTypeCode.Byte, "char" => PrimitiveTypeCode.Char, "int" => PrimitiveTypeCode.Int32, "long" => PrimitiveTypeCode.Int64, _ => PrimitiveTypeCode.Double });
        if (!core.TryFindType(name, out TypeDefinitionHandle handle)) throw new NotModeledException($"the type {name}");
        CilType found = CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, handle, (byte)SignatureTypeKind.ValueType));
        int count = core.Metadata.GetTypeDefinition(handle).GetGenericParameters().Count;
        return count == 0 ? found : core.Types.GetGenericInstantiation(found, [.. Enumerable.Repeat(core.Types.GetPrimitiveType(PrimitiveTypeCode.Int32), count)]);
    }

    private static IEnumerable<CilType> OwnStructs(CodeAssembly assembly)
    {
        foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
        {
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            CilType one = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, 0));
            if (definition.GetGenericParameters().Count == 0 && !definition.BaseType.IsNil && CodeTypes.IsStruct(one) && !assembly.IsMadeByCompiler(handle)) yield return one;
        }
    }

    // ---- what a declaration asks for ------------------------------------------------------

    /// <summary>Whether .NET lets types stand for the type parameters of a method.</summary>
    /// <param name="method">The method as the file has it.</param>
    /// <param name="types">What stands for each, those of its type first, or null for any class. Of classes that nobody names it is not asked here what they have: the model speaks of those that fit.</param>
    public static bool Fit(CilMethod method, IReadOnlyList<CilType?> types) => Fit(method, [.. AnyClass.ParametersIn(method).Select(static p => p.Parameter)], types);

    private static bool Fit(CilMethod method, GenericParameter[] parameters, IReadOnlyList<CilType?> types)
    {
        CilContext context = AnyClass.Of(method, types).Context;
        for (int i = 0; i < parameters.Length; i++)
            if (types[i] is { } type && !Fits(method.Assembly, parameters[i], type, context)) return false;
        return true;
    }

    private static bool Fits(CodeAssembly assembly, GenericParameter parameter, CilType type, CilContext context)
    {
        bool isStruct = CodeTypes.IsStruct(type);
        if (type.IsPlace || type.Is(PrimitiveTypeCode.Void) || type.Text.EndsWith('*')) return false;
        if ((parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0 && isStruct) return false;
        if ((parameter.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0 && (!isStruct || type.Element?.Text == "System.Nullable`1")) return false;
        if (isStruct && IsRefStruct(assembly, type) && (parameter.Attributes & GenericParameterAttributes.AllowByRefLike) == 0) return false;
        foreach (GenericParameterConstraintHandle handle in parameter.GetConstraints())
        {
            CilType asked = CilMethod.TypeAt(assembly, assembly.Metadata.GetGenericParameterConstraint(handle).Type, context);
            // The compiler writes `unmanaged` as a mark at `ValueType`.
            if (asked.Modifier is { Type.Text: "System.Runtime.InteropServices.UnmanagedType" } && assembly.Library.MemoryLayouts.Of(type).Leaves.Any(static l => l.Kind is LeafKind.Object or LeafKind.Place)) return false;
            asked = CodeTypes.AsInSignature(MemoryLayouts.Unmarked(asked));
            if (!MemoryTranslator.MayBeBelow(type, asked)) return false;
        }
        return true;
    }

    private static bool IsRefStruct(CodeAssembly assembly, CilType type)
    {
        (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, assembly);
        return CodeTypes.IsRefStruct(home, handle);
    }
}
