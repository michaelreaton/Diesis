// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Globalization;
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

    /// <summary>For how many structs is asked in all whether they can stand for a type parameter, before nothing is found.</summary>
    private const int MostTries = 20_000;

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
            // Without a call in the assembly, the other methods of its type say what stands for the parameters of that. For the rest, and for all where nobody uses the type, structs are tried out.
            if (all.Count == 0)
            {
                CilType?[][] ofType = [.. OfItsType(assembly.Uses).Concat(OfItsType(assembly.OpenUses)).Select(types => (CilType?[])[.. types.Select((t, i) => canBeClass[i] && !belongTogether ? null : t)])];
                foreach (CilType?[] types in ofType.DefaultIfEmpty([]).SelectMany(known => TriedOut(method, parameters, canBeClass, known).Take(Usual.Length))) all.Add(AnyClass.Of(method, types));
            }
        }
        if (withOwnStructs) all.AddRange(used.Select(types => AnyClass.Of(method, [.. types.Select(static t => CodeTypes.IsStruct(t) ? t : null)])));
        return [.. all.Select(static m => AnyClass.Shared(m).Method).Distinct()];

        CilType[][] UsesOf(CodeUses uses)
            => [.. uses.Generic[method.Handle].Where(static u => !GrowingTypes.IsTooLong(u)).Select(static u => (CilType[])[.. u.Context.OfType, .. u.TypeArguments]).Where(t => t.Length == parameters.Length)];

        // A type inside of another one begins with the parameters of that.
        CilType[][] OfItsType(CodeUses uses)
        {
            for (TypeDefinitionHandle type = method.DeclaringType; !type.IsNil; type = assembly.Metadata.GetTypeDefinition(type).GetDeclaringType())
            {
                int count = assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count;
                if (count == 0) break;
                CilType[][] found = [.. uses.GenericOfType[type].Where(static u => !GrowingTypes.IsTooLong(u)).Select(static u => (CilType[])[.. u.Context.OfType]).Where(t => t.Length == count).DistinctBy(CilContext.TextOf)];
                if (found.Length > 0) return found;
            }
            return [];
        }
    }

    /// <summary>Choices of types for the parameters of a method that .NET lets stand there. Where a class can stand it is always any class. For the others the usual structs are tried, then those of the assembly.</summary>
    /// <param name="method">The method as the file has it.</param>
    /// <param name="parameters">Its type parameters, those of its type first.</param>
    /// <param name="canBeClass">Whether a class can stand for each.</param>
    /// <param name="known">What stands for the first ones.</param>
    private static IEnumerable<CilType?[]> TriedOut(CilMethod method, GenericParameter[] parameters, bool[] canBeClass, CilType?[] known)
    {
        if (known.Length == parameters.Length)
        {
            yield return known;
            yield break;
        }
        CodeAssembly assembly = method.Assembly;
        CilType[] structs = [.. Usual.Select(name => Named(assembly, name)), .. OwnStructs(assembly)];
        // The same one for all, as `Swap<int, int>`.
        bool isOneForAll = false;
        foreach (CilType one in structs)
        {
            CilType?[] types = [.. known, .. canBeClass[known.Length..].Select(c => c ? null : one)];
            if (!Fit(method, parameters, types)) continue;
            isOneForAll = true;
            yield return types;
        }
        if (isOneForAll) yield break;
        // What is asked of one can name a later one, as in `where A : struct, IWork<B>`. So it is asked when both are there.
        int[] complete = [.. parameters.Select((p, i) => NamedBy(assembly, p).Append(i).Max())];
        int left = MostTries;
        foreach (CilType?[] types in Next(known)) yield return types;

        IEnumerable<CilType?[]> Next(CilType?[] types)
        {
            int at = types.Length;
            if (at == parameters.Length)
            {
                yield return types;
                yield break;
            }
            foreach (CilType? one in canBeClass[at] ? (IEnumerable<CilType?>)[null] : structs)
            {
                if (--left < 0) yield break;
                CilType?[] more = [.. types, one];
                CilContext context = AnyClass.Of(method, [.. more, .. Enumerable.Repeat(structs[0], parameters.Length - more.Length)]).Context;
                if (Enumerable.Range(0, more.Length).Any(i => complete[i] == at && more[i] is { } type && !Fits(assembly, parameters[i], type, context))) continue;
                foreach (CilType?[] whole in Next(more)) yield return whole;
            }
        }
    }

    private static bool NamesOther(CodeAssembly assembly, GenericParameter parameter) => NamedBy(assembly, parameter).Any(i => i != PlaceOf(assembly, parameter));

    /// <summary>Which type parameters are named in what is asked of one, by their place among those of the type and then of the method.</summary>
    private static List<int> NamedBy(CodeAssembly assembly, GenericParameter parameter)
    {
        int ofType = OfTypeAround(assembly, parameter);
        var all = new List<int>();
        foreach (GenericParameterConstraintHandle handle in parameter.GetConstraints())
        {
            EntityHandle asked = assembly.Metadata.GetGenericParameterConstraint(handle).Type;
            if (asked.Kind == HandleKind.TypeSpecification) Add(CilMethod.TypeAt(assembly, asked, CilContext.None));
        }
        return all;

        void Add(CilType type)
        {
            if (type.Kind == CilTypeKind.Other && type.Element is null && type.Text.StartsWith(AnyClass.Mark))
                all.Add(type.Text.StartsWith("!!", System.StringComparison.Ordinal) ? ofType + int.Parse(type.Text[2..], CultureInfo.InvariantCulture) : int.Parse(type.Text[1..], CultureInfo.InvariantCulture));
            foreach (CilType argument in type.Arguments) Add(argument);
            if (type.Element is { } element) Add(element);
        }
    }

    private static int PlaceOf(CodeAssembly assembly, GenericParameter parameter) => parameter.Index + OfTypeAround(assembly, parameter);

    /// <summary>How many type parameters of its type stand before those of a method, and none before those of a type.</summary>
    private static int OfTypeAround(CodeAssembly assembly, GenericParameter parameter)
        => parameter.Parent.Kind != HandleKind.MethodDefinition ? 0
            : assembly.Metadata.GetTypeDefinition(assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)parameter.Parent).GetDeclaringType()).GetGenericParameters().Count;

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
