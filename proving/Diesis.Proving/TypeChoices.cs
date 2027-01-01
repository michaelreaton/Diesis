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
internal static partial class TypeChoices
{
    /// <summary>Structs that a type parameter gets when it can have no class and the assembly itself puts nothing there: the usual numbers, one with several fields, one of an enum, and one that is generic.</summary>
    private static readonly string[] Usual = ["bool", "byte", "char", "int", "long", "double", "System.Guid", "System.DateTime", "System.DayOfWeek", "System.ValueTuple`2"];

    /// <summary>How many structs are looked at for a method before nothing is found.</summary>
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
                foreach (CilType?[] types in ofType.DefaultIfEmpty([]).SelectMany(known => TriedOut(method, parameters, canBeClass, belongTogether, known).Take(Usual.Length))) all.Add(AnyClass.Of(method, types));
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

    /// <summary>Some choices that fit a method for which only structs can stand somewhere. What its assembly uses is not looked at, as that takes a look at all of its code.</summary>
    public static IEnumerable<CilMethod> ExamplesFor(CilMethod method)
    {
        GenericParameter[] parameters = [.. AnyClass.ParametersIn(method).Select(static p => p.Parameter)];
        bool[] canBeClass = [.. parameters.Select(p => AnyClass.CanBeClass(method.Assembly, p))];
        return TriedOut(method, parameters, canBeClass, parameters.Where((_, i) => !canBeClass[i]).Any(p => NamesOther(method.Assembly, p)), []).Take(Usual.Length).Select(types => AnyClass.Of(method, types));
    }

    /// <summary>
    /// Choices of types for the parameters of a method that .NET lets stand there. First one struct is tried for all parameters for which only a struct can stand, and any class for the others. If none fits, the interfaces that are asked say which
    /// structs there are. If there are none, a struct that nobody has written stands there, see <see cref="StandIns"/>.
    /// </summary>
    /// <param name="method">The method as the file has it.</param>
    /// <param name="parameters">Its type parameters, those of its type first.</param>
    /// <param name="canBeClass">Whether a class can stand for each.</param>
    /// <param name="belongTogether">Whether what is asked of a struct names another parameter. Then one of them says what the other one is.</param>
    /// <param name="known">What stands for the first ones.</param>
    private static IEnumerable<CilType?[]> TriedOut(CilMethod method, GenericParameter[] parameters, bool[] canBeClass, bool belongTogether, CilType?[] known)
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
        foreach (CilType one in belongTogether ? [] : structs)
        {
            CilType?[] types = [.. known, .. canBeClass[known.Length..].Select(c => c ? null : one)];
            if (!Fit(method, parameters, types)) continue;
            isOneForAll = true;
            yield return types;
        }
        if (isOneForAll) yield break;
        bool isFound = false;
        foreach (CilType?[] types in new Search(method, parameters, canBeClass).Find(known, structs))
        {
            isFound = true;
            yield return types;
        }
        if (isFound) yield break;
        foreach (CilType?[] types in new Search(method, parameters, canBeClass).WithStandIns(known, structs)) yield return types;
    }

    /// <summary>The types for a method where a struct that nobody has written stands for some parameters. See <see cref="StandIns"/>.</summary>
    /// <param name="method">The method as the file has it.</param>
    /// <param name="chosen">What stands for the others, or null for any class.</param>
    /// <param name="isStandIn">For which parameters it stands.</param>
    /// <returns>Null where no such struct can stand.</returns>
    public static CilType?[]? WithStandIns(CilMethod method, CilType?[] chosen, bool[] isStandIn)
    {
        GenericParameter[] parameters = [.. AnyClass.ParametersIn(method).Select(static p => p.Parameter)];
        return new Search(method, parameters, [.. parameters.Select(p => AnyClass.CanBeClass(method.Assembly, p))]).WithStandIns(chosen, isStandIn);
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

    private static IEnumerable<CilType> OwnStructs(CodeAssembly assembly) => StructsIn(assembly).Where(static t => t.Kind != CilTypeKind.Generic);

    /// <summary>The structs of an assembly, without those that a compiler has made. What stands for the parameters of a generic one is open.</summary>
    internal static IEnumerable<CilType> StructsIn(CodeAssembly assembly)
    {
        if (assembly.Name == "System.Private.CoreLib") return Usual.Select(name => Named(assembly, name));
        return assembly.Metadata.TypeDefinitions.Where(handle => !assembly.Metadata.GetTypeDefinition(handle).BaseType.IsNil && !assembly.IsMadeByCompiler(handle)).Select(handle =>
        {
            CilType declared = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, 0));
            int count = assembly.Metadata.GetTypeDefinition(handle).GetGenericParameters().Count;
            return count == 0 ? declared : assembly.Types.GetGenericInstantiation(declared, [.. Enumerable.Range(0, count).Select(static i => new CilType(CilTypeKind.AnyClass, $"{AnyClass.Mark}?T{i}"))]);
        }).Where(CodeTypes.IsStruct);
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
