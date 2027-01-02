// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

internal static partial class TypeChoices
{
    /// <summary>
    /// Looks for types by what the declaration asks of a struct. For <c>where M : struct, IMonoid&lt;A&gt;</c> each struct with an <c>IMonoid</c> says what <c>A</c> is: <c>int</c> for a <c>Sum : IMonoid&lt;int&gt;</c>, and a list of any class for a
    /// <c>Joined&lt;T&gt; : IMonoid&lt;List&lt;T&gt;&gt;</c>.
    /// </summary>
    /// <remarks>What is open is a type of the kind <see cref="CilTypeKind.AnyClass"/>, here with a question mark in its name, which no other one has.</remarks>
    private sealed class Search
    {
        /// <summary>In <c>Twice&lt;Sum&gt;</c> a struct stands in another one. No deeper ones are looked for.</summary>
        private const int MostNested = 1;

        /// <summary>A type parameter for which only a struct can stand, and the interfaces that are asked of it.</summary>
        /// <param name="Open">The open type that stands for it.</param>
        /// <param name="Asked">The interfaces.</param>
        /// <param name="Depth">In how many structs it stands.</param>
        private sealed record Wanted(CilType Open, ImmutableArray<CilType> Asked, int Depth);

        private readonly CilMethod _method;
        private readonly GenericParameter[] _parameters;
        private readonly bool[] _canBeClass;
        private readonly CilType[] _open;
        private readonly CilContext _context;

        /// <summary>For each open type the type parameter that it stands for.</summary>
        private readonly Dictionary<string, (CodeAssembly Assembly, GenericParameter Parameter)> _parameterOf = [];
        private int _left = MostTries;

        public Search(CilMethod method, GenericParameter[] parameters, bool[] canBeClass)
        {
            (_method, _parameters, _canBeClass) = (method, parameters, canBeClass);
            _open = [.. parameters.Select(p => New(method.Assembly, p))];
            int ofType = method.Assembly.Metadata.GetTypeDefinition(method.DeclaringType).GetGenericParameters().Count;
            _context = new CilContext(_open[..ofType], _open[ofType..]);
        }

        /// <summary>Finds types for all type parameters.</summary>
        /// <param name="known">What stands for the first ones, or null where that is any class.</param>
        /// <param name="usual">What is tried for a struct of which no interface is asked.</param>
        public IEnumerable<CilType?[]> Find(CilType?[] known, CilType[] usual)
        {
            var found = ImmutableDictionary<string, CilType>.Empty;
            for (int i = 0; i < known.Length; i++)
                if (known[i] is { } type) found = found.Add(_open[i].Text, type);
            var wanted = ImmutableStack.CreateRange(WantedFor(_method.Assembly, _parameters, _open, _context, 0).Reverse());
            return Solve(wanted, found).SelectMany(all =>
            {
                // For the rest one struct is as good as another one, and the same one stands everywhere.
                CilType[] rest = [.. AnyClass.ParametersOf(_open.Select(o => Put(o, all))).Where(IsOnlyForStructs)];
                return rest.Length == 0 ? [all] : usual.Select(one => all.AddRange(rest.Select(r => KeyValuePair.Create(r.Text, one))));
            }).Select(TypesIn).OfType<CilType?[]>();
        }

        /// <summary>The same with a struct that nobody has written for each parameter for which only a struct can stand and of which something is asked.</summary>
        public IEnumerable<CilType?[]> WithStandIns(CilType?[] known, CilType[] usual)
        {
            CilType?[] all = [.. known, .. new CilType?[_open.Length - known.Length]];
            bool[] isLeft = [.. _canBeClass.Select((c, i) => !c && all[i] is null)], isStandIn = [.. isLeft.Select((l, i) => l && !AskedOf(_method.Assembly, _parameters[i], _context).IsEmpty)];
            foreach (CilType one in isLeft.SequenceEqual(isStandIn) ? usual[..1] : usual)
                if (WithStandIns([.. all.Select((t, i) => isLeft[i] && !isStandIn[i] ? one : t)], isStandIn) is { } types) yield return types;
        }

        /// <summary>The types when such a struct stands for some parameters. Null when .NET lets it not stand there, or when two of them ask for each other.</summary>
        public CilType?[]? WithStandIns(CilType?[] chosen, bool[] isStandIn)
        {
            ImmutableDictionary<string, CilType> found = chosen.Zip(_open).Where(static p => p.First is not null).ToImmutableDictionary(static p => p.Second.Text, static p => p.First!);
            var left = new List<int>(Enumerable.Range(0, _open.Length).Where(i => isStandIn[i]));
            while (left.Count > 0)
            {
                // One that names another one comes after that.
                int next = left.FindIndex(i => !AnyClass.ParametersOf(Asked(i)).Exists(o => left.Exists(l => l != i && _open[l].Text == o.Text)));
                if (next < 0) return null;
                int at = left[next];
                left.RemoveAt(next);
                found = found.Add(_open[at].Text, _method.Assembly.Library.StandIns.With([.. Asked(at)], _open[at]));
            }
            return TypesIn(found);

            IEnumerable<CilType> Asked(int i) => AskedOf(_method.Assembly, _parameters[i], _context).Select(a => Put(a, found));
        }

        private bool IsOnlyForStructs(CilType open) => _parameterOf.TryGetValue(open.Text, out (CodeAssembly Assembly, GenericParameter Parameter) of) && !AnyClass.CanBeClass(of.Assembly, of.Parameter);

        /// <summary>The types in the order of the parameters, with usual names for what is still open. Null when .NET lets one of them not stand there.</summary>
        private CilType?[]? TypesIn(ImmutableDictionary<string, CilType> found)
        {
            CilType[] types = [.. _open.Select(o => Put(o, found))];
            List<CilType> open = AnyClass.ParametersOf(types);
            var names = new HashSet<string>(open.Where(o => !_parameterOf.ContainsKey(o.Text)).Select(AnyClass.NameOf));
            ImmutableDictionary<string, CilType> named = open.Where(o => _parameterOf.ContainsKey(o.Text))
                .ToImmutableDictionary(static o => o.Text, o => AnyClass.New(_parameterOf[o.Text].Assembly.Metadata.GetString(_parameterOf[o.Text].Parameter.Name), names));
            types = [.. types.Select(t => Put(t, named))];
            return types.All(t => IsPossible(t, _method.Assembly)) && Fit(_method, _parameters, types) ? types : null;
        }

        /// <summary>Finds a struct for the first of some parameters that has all that is asked of it, and then goes on with the others.</summary>
        private IEnumerable<ImmutableDictionary<string, CilType>> Solve(ImmutableStack<Wanted> wanted, ImmutableDictionary<string, CilType> found)
        {
            if (wanted.IsEmpty) return [found];
            wanted = wanted.Pop(out Wanted first);
            if (first.Asked.IsEmpty) return Solve(wanted, found);
            CilType asked = first.Asked[0], now = Put(first.Open, found);
            wanted = wanted.Push(first with { Asked = first.Asked[1..] });
            return now.Kind != CilTypeKind.AnyClass
                ? MemoryTranslator.OfDeclaration(now, asked).Select(above => IsOne(above, asked, found)).OfType<ImmutableDictionary<string, CilType>>().SelectMany(f => Solve(wanted, f))
                : WaysTo(asked).SelectMany(w =>
                {
                    (StructWay way, Wanted[] more) = Renamed(w, first.Depth + 1);
                    return (first.Depth < MostNested || more.Length == 0) && IsOne(now, way.Struct, found) is { } f && IsOne(way.Above, asked, f) is { } both ? Solve(more.Aggregate(wanted, static (all, one) => all.Push(one)), both) : [];
                });
        }

        /// <summary>The structs with an interface: the usual ones, those of the assembly, of the one that declares the interface, and of the others that the assembly names.</summary>
        private IEnumerable<StructWay> WaysTo(CilType above)
        {
            CodeAssembly own = _method.Assembly, core = own.Library.Load("System.Private.CoreLib");
            CodeAssembly home = CilMethod.DefinitionOf(above, own).Assembly;
            return ((CodeAssembly[])[core, own, home]).Concat(MethodName.WithReferences(own, core)).Where(a => a == core || !a.IsPartOfDotnet).Distinct().SelectMany(a => a.StructWays.To(above, own)).TakeWhile(_ => --_left >= 0);
        }

        /// <summary>The same way with open types of its own, as a struct can stand for two parameters, and what the struct asks of them.</summary>
        private (StructWay Way, Wanted[] More) Renamed(StructWay way, int depth)
        {
            if (way.Struct.Kind != CilTypeKind.Generic) return (way, []);
            (CodeAssembly home, TypeDefinitionHandle type) = CilMethod.DefinitionOf(way.Struct, _method.Assembly);
            GenericParameter[] parameters = [.. home.Metadata.GetTypeDefinition(type).GetGenericParameters().Select(home.Metadata.GetGenericParameter)];
            CilType[] open = [.. parameters.Select(p => New(home, p))];
            ImmutableDictionary<string, CilType> names = way.Struct.Arguments.Zip(open).ToImmutableDictionary(static p => p.First.Text, static p => p.Second);
            return (new StructWay(Put(way.Struct, names), Put(way.Above, names)), [.. WantedFor(home, parameters, open, new CilContext(open, []), depth)]);
        }

        /// <summary>What is asked of the structs that stand for some type parameters.</summary>
        private static IEnumerable<Wanted> WantedFor(CodeAssembly assembly, GenericParameter[] parameters, CilType[] open, CilContext context, int depth)
            => parameters.Zip(open).Where(p => !AnyClass.CanBeClass(assembly, p.First)).Select(p => new Wanted(p.Second, AskedOf(assembly, p.First, context), depth)).Where(static w => !w.Asked.IsEmpty);

        private CilType New(CodeAssembly assembly, GenericParameter parameter)
        {
            var open = new CilType(CilTypeKind.AnyClass, $"{AnyClass.Mark}?{_parameterOf.Count}");
            _parameterOf.Add(open.Text, (assembly, parameter));
            return open;
        }

        // ---- two types that have to be one ----------------------------------------------------

        /// <summary>What stands for the open types when two types are one. Null when they never are.</summary>
        private ImmutableDictionary<string, CilType>? IsOne(CilType a, CilType b, ImmutableDictionary<string, CilType> found)
        {
            (a, b) = (Clean(Put(a, found)), Clean(Put(b, found)));
            if (CodeLibrary.IsOne(a, b)) return found;
            if (a.Kind != CilTypeKind.AnyClass) (a, b) = (b, a);
            if (a.Kind == CilTypeKind.AnyClass) return AnyClass.ParametersOf([b]).Any(o => o.Text == a.Text) ? null : found.Add(a.Text, b);
            if (a.Kind != b.Kind || a.Element is not { } first || b.Element is not { } second) return null;
            if (a.Kind != CilTypeKind.Generic) return a.Text[first.Text.Length..] == b.Text[second.Text.Length..] ? IsOne(first, second, found) : null;
            if (!CodeLibrary.IsOne(first, second) || a.Arguments.Length != b.Arguments.Length) return null;
            for (int i = 0; i < a.Arguments.Length; i++)
            {
                if (IsOne(a.Arguments[i], b.Arguments[i], found) is not { } more) return null;
                found = more;
            }
            return found;
        }

        private static CilType Clean(CilType type) => CodeTypes.AsInSignature(MemoryLayouts.Unmarked(type));

        /// <summary>A type with what stands for the open ones in it.</summary>
        private CilType Put(CilType type, ImmutableDictionary<string, CilType> found)
        {
            if (!AnyClass.IsIn(type)) return type;
            return type switch
            {
                { Kind: CilTypeKind.AnyClass } => found.TryGetValue(type.Text, out CilType? by) ? Put(by, found) : type,
                { Kind: CilTypeKind.Array } => _method.Assembly.Types.GetSZArrayType(Put(type.Element!, found)),
                { Kind: CilTypeKind.Generic } => _method.Assembly.Types.GetGenericInstantiation(type.Element!, [.. type.Arguments.Select(a => Put(a, found))]),
                _ => throw new NotModeledException($"{type.Text} for a type parameter", _method.Display),
            };
        }
    }

    /// <summary>The interfaces that are asked of what stands for a type parameter.</summary>
    private static ImmutableArray<CilType> AskedOf(CodeAssembly assembly, GenericParameter parameter, CilContext context)
        => [.. parameter.GetConstraints().Select(c => CodeTypes.AsInSignature(MemoryLayouts.Unmarked(CilMethod.TypeAt(assembly, assembly.Metadata.GetGenericParameterConstraint(c).Type, context))))
            .Where(static t => t.Kind is CilTypeKind.Named or CilTypeKind.Generic && t.Text is not ("System.ValueType" or "System.Enum"))];

    /// <summary>Whether .NET lets the types in a type stand there.</summary>
    private static bool IsPossible(CilType type, CodeAssembly from)
    {
        if (type.Kind != CilTypeKind.Generic) return type.Element is not { } element || IsPossible(element, from);
        (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, from);
        var context = new CilContext(type.Arguments, []);
        return home.Metadata.GetTypeDefinition(handle).GetGenericParameters().Select(home.Metadata.GetGenericParameter).Zip(type.Arguments)
            .All(p => (p.Second.Kind == CilTypeKind.AnyClass ? AnyClass.CanBeClass(home, p.First) : Fits(home, p.First, p.Second, context)) && IsPossible(p.Second, from));
    }
}
