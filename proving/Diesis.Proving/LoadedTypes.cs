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

namespace Diesis.Proving;

/// <summary>
/// Which types .NET loads. C# compiles some that it does not load: with an object over a number, with offsets in a generic type, or with more bytes than a type may have. Then every method fails that
/// names the type, also where it only calls a static method, and no code says so.
/// </summary>
internal sealed class LoadedTypes
{
    /// <summary>Half of what .NET allows, so that nothing depends on the last byte between two fields.</summary>
    private const long MostBytes = 1 << 26;

    /// <summary>No program needs so many types behind one, or a name of so many letters. But a few lines can ask for thousands of millions.</summary>
    private const int MostTypes = 10_000, MostLetters = 100_000;

    /// <summary>So many generic types can be read for the constructors of one. They can name each other with more and more around their type arguments, or twice each.</summary>
    private const int MostWithConstructors = 300;

    private readonly HashSet<(CodeAssembly, TypeDefinitionHandle)> _loaded = [];
    private readonly Dictionary<(CodeAssembly, TypeDefinitionHandle), string> _refused = [];

    /// <summary>A number for each type with its type arguments, by the place of its declaration and the numbers of these: two libraries can have a type of the same name.</summary>
    private readonly Dictionary<string, int> _numbers = [];

    /// <summary>The types that are loaded with all that stands for type parameters in what .NET loads with them.</summary>
    private readonly HashSet<int> _loadedWith = [];

    /// <summary>How many bytes the fields of a type need, and what their place is a multiple of.</summary>
    private readonly Dictionary<int, (long Bytes, int Multiple)> _bytes = [];

    /// <summary>What a value of a type has in it.</summary>
    private readonly Dictionary<int, Contents> _contents = [];

    /// <summary>The generic types with what stands for their type parameters whose constructors have been looked at, or are now.</summary>
    private readonly HashSet<int> _withConstructors = [];

    /// <summary>Those of them that are still to be looked at.</summary>
    private readonly Queue<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments)> _constructorsToAsk = new();

    /// <summary>Whether they are looked at now.</summary>
    private bool _asksConstructors;

    /// <summary>What the type parameters of a type ask for, and those of its methods.</summary>
    private readonly Dictionary<(CodeAssembly, TypeDefinitionHandle), (EntityHandle[] ByType, EntityHandle[] ByMethods)> _asked = [];

    /// <summary>What instructions name, and whether one of them read a static field there.</summary>
    private readonly HashSet<(CodeAssembly, EntityHandle, bool OfStaticField)> _named = [];

    /// <summary>The methods whose own code has been looked at.</summary>
    private readonly HashSet<(CodeAssembly, EntityHandle)> _read = [];

    /// <summary>Refuses a method that names a type which .NET may not load. Whoever says what a call does without a model of the method asks for its code with <see cref="CilMethod.BodyToFollow"/>.</summary>
    /// <param name="method">The method. One without code of its own, or that comes with .NET, names nothing.</param>
    public void Require(CilMethod method)
    {
        if (method.Address == 0 || method.Assembly.IsPartOfDotnet) return;
        bool isGeneric = IsGeneric(method);
        if (!isGeneric && _read.Contains((method.Assembly, method.Handle))) return;
        MethodBodyBlock body = method.Assembly.BodyAt(method.Address);
        Require(method, body, CilCode.Read(body.GetILReader(), method.Display),
            body.LocalSignature.IsNil ? [] : method.Assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(method.Assembly.Types, method.Context));
        if (!isGeneric) _read.Add((method.Assembly, method.Handle));
    }

    /// <summary>Whether other types can stand for type parameters in the next method of this name, also when nothing stands for them here.</summary>
    private static bool IsGeneric(CilMethod method) => method.IsOpen || method.Context.OfType.Count + method.Context.OfMethod.Count > 0;

    /// <summary>
    /// Refuses a type when its static constructor names one that .NET may not load, with what stands for the type parameters. That the constructor ends is known for all that can stand there, and .NET runs it for each of them.
    /// One that calls a method of the program has no model in a generic type. So there is no other code to look at.
    /// </summary>
    /// <param name="method">A method of the type.</param>
    public void RequireStart(CilMethod method)
    {
        if (method.Context.OfType.Count > 0 && CilMethod.StaticConstructorOf(method.Assembly, method.DeclaringType) is { IsNil: false } constructor)
            Require(new CilMethod(method.Assembly, constructor, new CilContext(method.Context.OfType, [])));
    }

    /// <summary>
    /// Whether the blocks for exceptions lie as ECMA-335 has it (II.19): two of them have nothing in common, or the first one is inside of a part of the other as a whole. Only blocks that catch can belong to the same <c>try</c>.
    /// C# writes all of them so. .NET runs some methods in which they lie in another way, such as one with a <c>try</c> in a handler that stands in the list behind the <c>try</c> of that handler. Those are refused as well.
    /// </summary>
    private static bool AreInOrder(ImmutableArray<ExceptionRegion> regions)
    {
        for (int i = 0; i < regions.Length; i++)
        {
            (Part watched, Part handler) = PartsOf(regions[i]);
            if (!watched.IsApartFrom(handler)) return false;
            foreach (ExceptionRegion later in regions.AsSpan()[(i + 1)..])
            {
                (Part laterWatched, Part laterHandler) = PartsOf(later);
                if (watched == laterWatched ? Catches(regions[i]) && Catches(later) && handler.IsApartFrom(laterHandler)
                    : (watched.IsIn(laterWatched) && handler.IsIn(laterWatched)) || (watched.IsIn(laterHandler) && handler.IsIn(laterHandler))
                    || (watched.IsApartFrom(laterWatched) && watched.IsApartFrom(laterHandler) && handler.IsApartFrom(laterWatched) && handler.IsApartFrom(laterHandler))) continue;
                return false;
            }
        }
        return true;

        static bool Catches(ExceptionRegion region) => region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter;

        // The condition stands before the block that it is for.
        static (Part Watched, Part Handler) PartsOf(ExceptionRegion region) => (new Part(region.TryOffset, region.TryOffset + region.TryLength),
            new Part(region.Kind == ExceptionRegionKind.Filter ? region.FilterOffset : region.HandlerOffset, region.HandlerOffset + region.HandlerLength));
    }

    /// <summary>A part of the code of a method.</summary>
    private readonly record struct Part(int From, int To)
    {
        public bool IsIn(Part other) => From >= other.From && To <= other.To;

        public bool IsApartFrom(Part other) => To <= other.From || other.To <= From;
    }

    /// <summary>Refuses a method that names a type which .NET may not load. Where in the code does not matter: .NET can ask for the type when it compiles the method.</summary>
    /// <param name="method">The method.</param>
    /// <param name="body">What it has beside its code: the types that it catches.</param>
    /// <param name="code">All of its code.</param>
    /// <param name="locals">The types of its variables.</param>
    public void Require(CilMethod method, MethodBodyBlock body, IEnumerable<CilInstruction> code, IEnumerable<CilType> locals)
    {
        if (!AreInOrder(body.ExceptionRegions)) throw new NotModeledException("a damaged try block");
        // .NET asks for these when an exception comes by, also when an earlier one takes it.
        foreach (ExceptionRegion region in body.ExceptionRegions)
            if (region.Kind == ExceptionRegionKind.Catch) Require(CilMethod.TypeAt(method.Assembly, region.CatchType, method.Context));
        Require(TypeOf(method.Assembly, method.DeclaringType, method.Context.OfType));
        foreach (CilType type in method.Context.OfType.Concat(method.Context.OfMethod).Concat(method.Signature.ParameterTypes).Append(method.Signature.ReturnType).Concat(locals).Concat(AskedBy(method))) Require(type);
        bool isGeneric = IsGeneric(method);
        foreach (CilInstruction instruction in code)
        {
            if (!CilStack.NamesSomething(instruction.Operation)) continue;
            EntityHandle token = CilStack.TokenOf(instruction);
            // A delegate of it has the same token, and is no call. So this is asked before what was seen already.
            if (instruction.Operation == ILOpCode.Call && IsNamed(method.Assembly, token, "Log2") && TypesAt(method.Assembly, token, method.Context) is [var home, ..] && IsSigned(home))
                throw new NotModeledException(MethodTranslator.SignedLogarithm);
            bool isOfStaticField = instruction.Operation is ILOpCode.Ldsfld or ILOpCode.Ldsflda;
            if (!isGeneric && _named.Contains((method.Assembly, token, isOfStaticField))) continue;
            List<CilType> named = TypesAt(method.Assembly, token, method.Context);
            foreach (CilType type in named) Require(type);
            // Damaged code can name something else than a field here. It is refused where it is followed.
            if (isOfStaticField && named is [var holder, ..]) RequireConstructors(holder);
            // Another one of the same type parameters can stand for more bytes.
            if (!isGeneric) _named.Add((method.Assembly, token, isOfStaticField));
        }
    }

    /// <summary>Whether a type is one of the signed numbers of which .NET calculates the logarithm in its own way, or an interface that is asked for one of them, as in <c>T.Log2(x)</c>.</summary>
    private static bool IsSigned(CilType type)
        => (type.Text is "System.Int32" or "System.Int64" or "System.IntPtr" || (type.Arguments is [{ Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.IntPtr }]))
            && DefinitionOf(type) is { Assembly.Name: "System.Private.CoreLib" };

    private static bool IsNamed(CodeAssembly from, EntityHandle token, string name) => token.Kind switch
    {
        HandleKind.MethodDefinition => from.Metadata.StringComparer.Equals(from.Metadata.GetMethodDefinition((MethodDefinitionHandle)token).Name, name),
        HandleKind.MemberReference => from.Metadata.StringComparer.Equals(from.Metadata.GetMemberReference((MemberReferenceHandle)token).Name, name),
        _ => false,
    };

    /// <summary>
    /// Refuses a generic type when one of its constructors names a type that .NET may not load, with what stands for the type parameters. The compiler keeps the object of a lambda in a static field of such a type, and the model
    /// of a method that reads the field has nothing of it: what these constructors do is known for all that can stand there.
    /// </summary>
    private void RequireConstructors(CilType type)
    {
        if (type.Arguments.Length == 0 || DefinitionOf(type) is not var (assembly, handle) || assembly.IsPartOfDotnet
            || !_withConstructors.Add(NumberOf(type, new Dictionary<CilType, int>(ReferenceEqualityComparer.Instance)))) return;
        // One can need the next, and so on. They are looked at one after the other and not one in the other, since a chain of them can be longer than the stack.
        _constructorsToAsk.Enqueue((assembly, handle, type.Arguments));
        if (_asksConstructors) return;
        bool isDone = false;
        try
        {
            _asksConstructors = true;
            for (int asked = 1; _constructorsToAsk.TryDequeue(out (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments) next); asked++)
            {
                if (asked > MostWithConstructors) throw Refusal();
                foreach (CilMethod constructor in CilMethod.OfType(next.Assembly, next.Type))
                    if (constructor.IsConstructor || constructor.IsStaticConstructor) Require(new CilMethod(next.Assembly, constructor.Handle, new CilContext(next.Arguments, [])));
            }
            isDone = true;
        }
        finally
        {
            // Of those that have been looked at, some may need one that is refused.
            if (!isDone) _withConstructors.Clear();
            _constructorsToAsk.Clear();
            _asksConstructors = false;
        }
    }

    /// <summary>What the type parameters of a method ask for: <c>where T : IComparable&lt;T&gt;</c>.</summary>
    private static IEnumerable<CilType> AskedBy(CilMethod method)
        => method.Assembly.IsPartOfDotnet ? [] : AskedBy(method.Assembly, method.Assembly.Metadata.GetMethodDefinition(method.Handle).GetGenericParameters()).Select(asked => CilMethod.TypeAt(method.Assembly, asked, method.Context));

    private static IEnumerable<EntityHandle> AskedBy(CodeAssembly assembly, GenericParameterHandleCollection parameters)
        => parameters.SelectMany(p => assembly.Metadata.GetGenericParameter(p).GetConstraints()).Select(c => assembly.Metadata.GetGenericParameterConstraint(c).Type);

    /// <summary>What a token names: a type, or the one with a method or field and those in its signature, and the types that stand for type parameters.</summary>
    private static List<CilType> TypesAt(CodeAssembly from, EntityHandle token, CilContext context, IReadOnlyList<CilType>? ofMethod = null)
    {
        MetadataReader metadata = from.Metadata;
        switch (token.Kind)
        {
            case HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification:
                return [CilMethod.TypeAt(from, token, context)];
            case HandleKind.MethodDefinition:
                MethodDefinition method = metadata.GetMethodDefinition((MethodDefinitionHandle)token);
                return [CilMethod.TypeAt(from, method.GetDeclaringType(), context), .. TypesOf(method.DecodeSignature(from.Types, new CilContext(context.OfType, ofMethod ?? [])))];
            case HandleKind.FieldDefinition:
                FieldDefinition field = metadata.GetFieldDefinition((FieldDefinitionHandle)token);
                return [CilMethod.TypeAt(from, field.GetDeclaringType(), context), field.DecodeSignature(from.Types, context)];
            case HandleKind.MemberReference:
                MemberReference member = metadata.GetMemberReference((MemberReferenceHandle)token);
                List<CilType> parent = TypesAt(from, member.Parent, context);
                var inside = new CilContext(parent is [var owner, ..] ? owner.Arguments : [], ofMethod ?? []);
                return [.. parent, .. member.GetKind() == MemberReferenceKind.Field ? [member.DecodeFieldSignature(from.Types, inside)] : TypesOf(member.DecodeMethodSignature(from.Types, inside))];
            case HandleKind.MethodSpecification:
                MethodSpecification generic = metadata.GetMethodSpecification((MethodSpecificationHandle)token);
                ImmutableArray<CilType> given = generic.DecodeSignature(from.Types, context);
                return [.. TypesAt(from, generic.Method, context, given), .. given, .. MethodAt() is { } called ? AskedBy(called) : []];
            default:
                return [];
        }

        // What needs a method whose file is not there is refused for that.
        CilMethod? MethodAt()
        {
            try
            {
                return CilMethod.Resolve(from, token, context);
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }

    private static IEnumerable<CilType> TypesOf(MethodSignature<CilType> signature) => signature.ParameterTypes.Prepend(signature.ReturnType);

    /// <summary>Refuses a type that code names, with what stands for its type parameters, also in the types that .NET loads with it.</summary>
    private void Require(CilType type)
    {
        var seen = new HashSet<int>();
        var numbers = new Dictionary<CilType, int>(ReferenceEqualityComparer.Instance);
        var open = new Stack<CilType>(PartsOf(type));
        while (open.TryPop(out CilType? next))
        {
            if (DefinitionOf(next) is not var (assembly, handle)) continue;
            // After this, the types that it is loaded with come to an end.
            Require(assembly, handle);
            if (IsStruct(next) && !IsValue(assembly, handle)) throw Refusal();
            if ((next.Arguments.Length == 0 && assembly.IsPartOfDotnet) || (NumberOf(next, numbers) is var number && (_loadedWith.Contains(number) || !seen.Add(number)))) continue;
            if (seen.Count > MostTypes || next.Text.Length > MostLetters || BytesOf(next, numbers).Bytes > MostBytes) throw Refusal();
            // In what comes with .NET, nothing is made of a type but what stands beside it.
            if (assembly.IsPartOfDotnet) continue;
            foreach (CilType with in LoadedWith(assembly, handle, new CilContext(next.Arguments, [])).SelectMany(PartsOf)) open.Push(with);
        }
        _loadedWith.UnionWith(seen);
    }

    private static CilType TypeOf(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments)
        => CilMethod.TypeAt(assembly, type, CilContext.None) is var named && arguments.Count == 0 ? named : assembly.Types.GetGenericInstantiation(named, [.. arguments]);

    /// <param name="type">The type.</param>
    /// <param name="known">The numbers of the types that were asked for before. One type often stands for two type parameters, and so on.</param>
    private int NumberOf(CilType type, Dictionary<CilType, int> known)
    {
        if (known.TryGetValue(type, out int number)) return number;
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw Refusal();
        string own = DefinitionOf(type) is var (assembly, handle) ? $"{assembly.Name}:{assembly.ModuleId:N}:{MetadataTokens.GetRowNumber(handle)}" : $"{type.Kind}:{type.Text}";
        IEnumerable<CilType> parts = type.Kind == CilTypeKind.Generic || type.Element is null ? type.Arguments : [type.Element];
        string text = $"{own}({string.Join(',', parts.Select(p => NumberOf(p, known)))})";
        if (!_numbers.TryGetValue(text, out number)) _numbers.Add(text, number = _numbers.Count);
        known.Add(type, number);
        return number;
    }

    /// <summary>
    /// Refuses a type when something in its declaration names one that .NET may not load. .NET loads a type with those that it is derived from, with the one around it, with the structs in its fields and with what the type
    /// parameters ask for, and asks for the classes in its fields and methods when code uses them. When that is depends on the compiler of .NET, so it is not asked here.
    /// </summary>
    private void Require(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        if (_loaded.Contains((assembly, type))) return;
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)> { (assembly, type) };
        var open = new Stack<(CodeAssembly, TypeDefinitionHandle)>(seen);
        while (open.TryPop(out (CodeAssembly Assembly, TypeDefinitionHandle Type) next))
        {
            // What comes with .NET is loaded.
            if (next.Assembly.IsPartOfDotnet || _loaded.Contains(next)) continue;
            if (_refused.TryGetValue(next, out string? known)) throw new NotModeledException(_refused[(assembly, type)] = known);
            try
            {
                RequireAlone(next.Assembly, next.Type);
            }
            catch (NotModeledException problem)
            {
                _refused[next] = _refused[(assembly, type)] = problem.Construct;
                throw;
            }
            foreach (CilType with in NamedBy(next.Assembly, next.Type).SelectMany(PartsOf))
            {
                if (DefinitionOf(with) is not var (home, other)) continue;
                if (IsStruct(with) && !IsValue(home, other)) throw new NotModeledException(_refused[(assembly, type)] = Refusal().Construct);
                if (seen.Add((home, other))) open.Push((home, other));
            }
        }
        // What is loaded already names nothing that is not.
        if (IsEndless(seen.Where(t => !t.Item1.IsPartOfDotnet && !_loaded.Contains(t)))) throw new NotModeledException(_refused[(assembly, type)] = Refusal().Construct);
        _loaded.UnionWith(seen);
    }

    /// <summary>
    /// Whether one of these types needs others of itself without an end, as <c>class Row&lt;T&gt; : List&lt;Row&lt;Row&lt;T&gt;&gt;&gt;</c> does. The standard of .NET says how to know (ECMA-335, II.9.2): a way leads from a type
    /// parameter to each one for which it stands, alone or within another type, and there is no end when one of the second kind is part of a circle.
    /// </summary>
    private bool IsEndless(IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type)> types)
    {
        var ways = new Dictionary<(CodeAssembly, TypeDefinitionHandle, int), HashSet<((CodeAssembly, TypeDefinitionHandle, int) To, bool IsWithin)>>();
        foreach ((CodeAssembly assembly, TypeDefinitionHandle type) in types)
        {
            CilType[] own = [.. Enumerable.Range(0, assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count).Select(static i => new CilType(CilTypeKind.Other, $"!{i}"))];
            if (own.Length == 0) continue;
            foreach (CilType named in LoadedWith(assembly, type, new CilContext(own, [])).SelectMany(PartsOf))
            {
                if (named.Arguments.Length == 0 || DefinitionOf(named) is not var (home, other)) continue;
                for (int i = 0; i < named.Arguments.Length; i++)
                    foreach (CilType part in PartsOf(named.Arguments[i]))
                        if (Array.FindIndex(own, o => ReferenceEquals(o, part)) is >= 0 and var parameter)
                        {
                            if (!ways.TryGetValue((assembly, type, parameter), out HashSet<((CodeAssembly, TypeDefinitionHandle, int), bool)>? from)) ways.Add((assembly, type, parameter), from = []);
                            from.Add(((home, other, i), !ReferenceEquals(part, named.Arguments[i])));
                        }
            }
        }
        return ways.Any(from => from.Value.Any(way => way.IsWithin && Leads(way.To, from.Key)));

        bool Leads((CodeAssembly, TypeDefinitionHandle, int) from, (CodeAssembly, TypeDefinitionHandle, int) to)
        {
            var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle, int)> { from };
            var open = new Stack<(CodeAssembly, TypeDefinitionHandle, int)>(seen);
            while (open.TryPop(out (CodeAssembly, TypeDefinitionHandle, int) next))
            {
                if (next == to) return true;
                if (!ways.TryGetValue(next, out HashSet<((CodeAssembly, TypeDefinitionHandle, int) To, bool)>? further)) continue;
                foreach (((CodeAssembly, TypeDefinitionHandle, int) other, _) in further)
                    if (seen.Add(other)) open.Push(other);
            }
            return false;
        }
    }

    /// <summary>What the declaration of a type names.</summary>
    private IEnumerable<CilType> NamedBy(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        MetadataReader metadata = assembly.Metadata;
        TypeDefinition definition = metadata.GetTypeDefinition(type);
        foreach (CilType with in LoadedWith(assembly, type, CilContext.None)) yield return with;
        foreach (FieldDefinitionHandle field in definition.GetFields()) yield return metadata.GetFieldDefinition(field).DecodeSignature(assembly.Types, CilContext.None);
        foreach (CilType named in definition.GetMethods().SelectMany(m => TypesOf(metadata.GetMethodDefinition(m).DecodeSignature(assembly.Types, CilContext.None)))) yield return named;
    }

    /// <summary>
    /// What .NET loads with a type: what it is derived from, the type around it, the structs in its fields, and what its type parameters ask for. It also loads what the type parameters of its methods ask for, also of methods that
    /// nobody calls, but in a generic type only once and not for each choice of type arguments.
    /// </summary>
    private IEnumerable<CilType> LoadedWith(CodeAssembly assembly, TypeDefinitionHandle type, CilContext context)
    {
        MetadataReader metadata = assembly.Metadata;
        TypeDefinition definition = metadata.GetTypeDefinition(type);
        if (!definition.BaseType.IsNil) yield return CilMethod.TypeAt(assembly, definition.BaseType, context);
        foreach (InterfaceImplementationHandle one in definition.GetInterfaceImplementations()) yield return CilMethod.TypeAt(assembly, metadata.GetInterfaceImplementation(one).Interface, context);
        // Its type parameters are the first ones of the type in it.
        if (definition.GetDeclaringType() is { IsNil: false } around)
            yield return TypeOf(assembly, around, metadata.GetTypeDefinition(around).GetGenericParameters().Count is var count && context.OfType.Count >= count ? [.. context.OfType.Take(count)] : []);
        foreach (FieldDefinitionHandle field in definition.GetFields())
            if (Unmarked(metadata.GetFieldDefinition(field).DecodeSignature(assembly.Types, context)) is var content && IsStruct(content)) yield return content;
        if (!_asked.TryGetValue((assembly, type), out (EntityHandle[] ByType, EntityHandle[] ByMethods) asked))
            _asked.Add((assembly, type), asked = ([.. AskedBy(assembly, definition.GetGenericParameters())], [.. definition.GetMethods().SelectMany(m => AskedBy(assembly, metadata.GetMethodDefinition(m).GetGenericParameters()))]));
        foreach (EntityHandle one in asked.ByType) yield return CilMethod.TypeAt(assembly, one, context);
        foreach (EntityHandle one in asked.ByMethods) yield return CilMethod.TypeAt(assembly, one, CilContext.None);
    }

    /// <summary>Whether a type is a struct or an enum. What names it says so, too, and .NET does not load what says it of a class. The class <c>System.Enum</c> of .NET is derived from <c>System.ValueType</c> itself.</summary>
    private static bool IsValue(CodeAssembly assembly, TypeDefinitionHandle type)
        => !(assembly.Name == "System.Private.CoreLib" && assembly.NameOf(type) == "System.Enum") && assembly.Metadata.GetTypeDefinition(type).BaseType is { IsNil: false } below && assembly.IsOfCoreLib(below) && assembly.NameOf(below) is "System.ValueType" or "System.Enum";

    private static bool IsStruct(CilType type) => type.Kind == CilTypeKind.Generic ? type.Element!.IsValueType : type is { Kind: CilTypeKind.Named, IsValueType: true };

    /// <summary>The type of a field without a mark such as that of <c>volatile</c>.</summary>
    public static CilType Unmarked(CilType type)
    {
        while (type is { Modifier: not null, IsPlace: false, Element: { } element }) type = element;
        return type;
    }

    /// <summary>A type and all that its name has in it, each once.</summary>
    private static List<CilType> PartsOf(CilType type)
    {
        List<CilType> parts = [type];
        var seen = new HashSet<CilType>(ReferenceEqualityComparer.Instance) { type };
        for (int i = 0; i < parts.Count; i++)
        {
            foreach (CilType argument in parts[i].Arguments)
                if (seen.Add(argument)) parts.Add(argument);
            if (parts[i].Element is { } element && seen.Add(element)) parts.Add(element);
            if (parts.Count > MostTypes) throw Refusal();
        }
        return parts;
    }

    private void RequireAlone(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        // It is asked for here also when nothing asks for a field that it writes.
        _ = CilMethod.StaticConstructorOf(assembly, type);
        FieldDefinition[] fields = [.. definition.GetFields().Select(assembly.Metadata.GetFieldDefinition)];
        FieldDefinition[] ofObjects = [.. fields.Where(static f => (f.Attributes & FieldAttributes.Static) == 0)];
        if (!MayBeDerived(assembly, definition, ofObjects.Length) || IsAboveItself(assembly, type) || NarrowsFinalizer(assembly, definition)) throw Refusal();
        // A span only stands in variables and in structs that do so, too.
        bool mayHaveSpans = CodeTypes.IsRefStruct(assembly, type);
        // The compiler puts a constant into the code that reads it, and there is no field to write to. So it is not `readonly`, and no object has one.
        if (fields.Any(static f => (f.Attributes & FieldAttributes.Literal) != 0 && (f.Attributes & (FieldAttributes.Static | FieldAttributes.InitOnly)) != FieldAttributes.Static)) throw Refusal();
        foreach (FieldDefinition field in fields)
            if (Unmarked(field.DecodeSignature(assembly.Types, CilContext.None)) is var content
                && (content.Is(PrimitiveTypeCode.Void) || ((!mayHaveSpans || (field.Attributes & FieldAttributes.Static) != 0) && IsOnlyForVariables(content)))) throw Refusal();
        // These are the numbers that `Pack` may have.
        if (definition.GetLayout().PackingSize is not (0 or 1 or 2 or 4 or 8 or 16 or 32 or 64 or 128)) throw Refusal();
        bool hasOffsets = (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
        if (hasOffsets && !FieldPlaces.AreLoaded(assembly, type)) throw new NotModeledException("a type with a layout of its own");
        if (ElementsIn(assembly, definition) is not null && (ofObjects.Length != 1 || hasOffsets || definition.GetLayout().Size != 0 || !CodeTypes.IsStruct(assembly, type))) throw Refusal();
        if (BytesOf(TypeOf(assembly, type, []), []).Bytes > MostBytes) throw Refusal();
    }

    /// <summary>
    /// Whether a type has a base type that it can have. An interface is derived from nothing, and nothing from an interface or from a class that is the last one. A library can have made its class the last one after this one was
    /// compiled. And only some types, each of its own form, are derived from those with which .NET marks an array, a delegate, an enum and a struct.
    /// </summary>
    private static bool MayBeDerived(CodeAssembly assembly, TypeDefinition type, int fields)
    {
        if (type.BaseType.IsNil) return true;
        if ((type.Attributes & TypeAttributes.Interface) != 0) return false;
        if (DefinitionOf(CilMethod.TypeAt(assembly, type.BaseType, CilContext.None)) is not var (home, below)) return true;
        if ((home.Metadata.GetTypeDefinition(below).Attributes & (TypeAttributes.Sealed | TypeAttributes.Interface)) != 0) return false;
        bool isLast = (type.Attributes & TypeAttributes.Sealed) != 0;
        return home.Name != "System.Private.CoreLib" || assembly == home || home.NameOf(below) switch
        {
            "System.Array" or "System.Delegate" => false,
            "System.Enum" => isLast && fields == 1,
            "System.MulticastDelegate" => isLast && fields == 0,
            "System.ValueType" => isLast,
            _ => true,
        };
    }

    /// <summary>Whether a class is derived from itself, or an interface asks for itself. C# does not compile that.</summary>
    private static bool IsAboveItself(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
        var open = new Stack<(CodeAssembly, TypeDefinitionHandle)>([(assembly, type)]);
        while (open.TryPop(out (CodeAssembly Assembly, TypeDefinitionHandle Type) next))
        {
            // Nothing that comes with .NET is derived from a type of anybody else.
            if (next.Assembly.IsPartOfDotnet) continue;
            TypeDefinition definition = next.Assembly.Metadata.GetTypeDefinition(next.Type);
            foreach (EntityHandle above in definition.GetInterfaceImplementations().Select(i => next.Assembly.Metadata.GetInterfaceImplementation(i).Interface).Append(definition.BaseType))
            {
                if (above.IsNil || DefinitionOf(CilMethod.TypeAt(next.Assembly, above, CilContext.None)) is not { } other) continue;
                if (other == (assembly, type)) return true;
                if (seen.Add(other)) open.Push(other);
            }
        }
        return false;
    }

    /// <summary>
    /// Whether a class has a finalizer that fewer can call than the <c>virtual</c> method of this name in a class below it, or one that this class made the last. C# only warns of such a method, and .NET does not take what C# then
    /// writes for <c>~Name()</c>.
    /// </summary>
    private static bool NarrowsFinalizer(CodeAssembly assembly, TypeDefinition type)
    {
        if (FinalizerIn(assembly, type) is not { } own || (own & MethodAttributes.NewSlot) != 0) return false;
        MethodAttributes access = own & MethodAttributes.MemberAccessMask;
        CodeAssembly home = assembly;
        for (int i = 0; i < MostTypes && !type.BaseType.IsNil && DefinitionOf(CilMethod.TypeAt(home, type.BaseType, CilContext.None)) is var (below, handle); i++)
        {
            (home, type) = (below, below.Metadata.GetTypeDefinition(handle));
            if (FinalizerIn(home, type) is not { } other) continue;
            if ((other & MethodAttributes.Final) != 0) return true;
            // To a class of another assembly, `protected internal` is `protected`.
            return access != (other & MethodAttributes.MemberAccessMask) && !(home != assembly && access == MethodAttributes.Family && (other & MethodAttributes.MemberAccessMask) == MethodAttributes.FamORAssem);
        }
        return false;
    }

    /// <summary>The attributes of the finalizer that a class has itself. Null when it has none.</summary>
    internal static MethodAttributes? FinalizerIn(CodeAssembly home, TypeDefinition type)
    {
        foreach (MethodDefinitionHandle handle in type.GetMethods())
        {
            MethodDefinition method = home.Metadata.GetMethodDefinition(handle);
            if ((method.Attributes & MethodAttributes.Virtual) != 0 && home.Metadata.StringComparer.Equals(method.Name, "Finalize")
                && home.Declared(handle).Signature is { ParameterTypes.Length: 0, GenericParameterCount: 0 } signature && signature.ReturnType.Is(PrimitiveTypeCode.Void)) return method.Attributes;
        }
        return null;
    }

    private static bool IsOnlyForVariables(CilType type) => type.IsPlace || type.Is(PrimitiveTypeCode.TypedReference) || (DefinitionOf(type) is var (assembly, handle) && CodeTypes.IsRefStruct(assembly, handle));

    /// <summary>What a value has in it, and in the structs in it.</summary>
    [Flags]
    private enum Contents
    {
        None = 0,

        /// <summary>A number, a pointer, or room that is no field. A struct without fields has a byte of its own.</summary>
        Numbers = 1,

        /// <summary>A reference to an object.</summary>
        Objects = 2,

        /// <summary>Something of which nobody can say what it is, such as a type parameter, or a reference to a place.</summary>
        Unknown = 4,
    }

    private Contents ContentsOf(CilType content)
    {
        content = Unmarked(content);
        if (content.Kind == CilTypeKind.Primitive)
        {
            return content.Is(PrimitiveTypeCode.String) || content.Is(PrimitiveTypeCode.Object) ? Contents.Objects
                : content.Primitive is >= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.Double or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr ? Contents.Numbers : Contents.Unknown;
        }
        if (content.Kind == CilTypeKind.Array || content.Dimensions > 0) return Contents.Objects;
        if (content.Kind == CilTypeKind.Other) return !content.IsPlace && (content.Text.EndsWith('*') || content.Text == CilTypeReader.FunctionPointer) ? Contents.Numbers : Contents.Unknown;
        // What names a struct says that it is one, but not where it is the type of `this`.
        if (content.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || DefinitionOf(content) is not var (assembly, handle)) return Contents.Unknown;
        if (!IsValue(assembly, handle)) return Contents.Objects;
        int number = NumberOf(content, []);
        if (_contents.TryGetValue(number, out Contents known)) return known;
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) return Contents.Unknown;
        // A struct in a damaged file can have itself in a field.
        _contents.Add(number, Contents.Unknown);
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        // One that says how large it is, or where its fields are, may have room that is no field. One with rows of its field has nothing else in them.
        Contents all = (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout || definition.GetLayout().Size > 0 ? Contents.Numbers : Contents.None;
        var context = new CilContext(content.Arguments, []);
        foreach (FieldDefinition field in definition.GetFields().Select(assembly.Metadata.GetFieldDefinition))
            if ((field.Attributes & FieldAttributes.Static) == 0) all |= ContentsOf(field.DecodeSignature(assembly.Types, context));
        return _contents[number] = all == Contents.None ? Contents.Numbers : all;
    }

    /// <summary>Whether a value has no object, and no reference to a place, in it or in a struct in it.</summary>
    /// <param name="content">The type of the value.</param>
    public bool HoldsNoObject(CilType content) => ContentsOf(content) == Contents.Numbers;

    /// <summary>Whether a value may be one without an object. Where the type is not known, it may.</summary>
    /// <param name="content">The type of the value.</param>
    public bool MayBeNumbers(CilType content) => (ContentsOf(content) & Contents.Objects) == 0;

    /// <summary>
    /// Whether two variables can have bytes in common. They can in a type with <c>LayoutKind.Explicit</c>, which needs no <c>unsafe</c>, and so can numbers that are shown as others. It does not matter what else the two types
    /// have: one reason is known why they cannot. .NET loads no type in which an object lies over a number, so what has only objects in it is never where something without an object is.
    /// </summary>
    public bool MayShareBytes(CilType a, CilType b) => (ContentsOf(a), ContentsOf(b)) is not ((Contents.Objects, Contents.Numbers) or (Contents.Numbers, Contents.Objects));

    /// <summary>Whether a variable of one type can lie in one of another type, of which nothing else is known: each object is over an object, and each number over a number.</summary>
    public bool MayLieIn(CilType place, CilType inside)
    {
        Contents all = ContentsOf(place), part = ContentsOf(inside);
        return !(all == Contents.Numbers && (part & Contents.Objects) != 0) && !(all == Contents.Objects && (part & Contents.Numbers) != 0);
    }

    /// <summary>
    /// What the runtime goes by when it gives the fields of a struct their places: which numbers, objects and structs they are, in their order, and what the struct says about its layout. Two structs with the same text have their
    /// objects at the same places, whatever these are. One of the core library stands there by its own name, since the runtime treats some of them in a way of their own. Null when anything is not known.
    /// </summary>
    /// <param name="content">The type of the field.</param>
    public string? FormOf(CilType content)
    {
        var form = new StringBuilder();
        return Add(content) ? form.ToString() : null;

        bool Add(CilType type)
        {
            type = Unmarked(type);
            // A struct in a damaged file can have itself in a field.
            if (type.IsPlace || form.Length > MostLetters || !RuntimeHelpers.TryEnsureSufficientExecutionStack()) return false;
            if (type.Kind == CilTypeKind.Primitive)
            {
                if (type.Primitive is PrimitiveTypeCode.Void or PrimitiveTypeCode.TypedReference) return false;
                form.Append(type.Primitive is PrimitiveTypeCode.String or PrimitiveTypeCode.Object ? "object" : type.Primitive.ToString()).Append(' ');
                return true;
            }
            if (type.Kind == CilTypeKind.Other)
            {
                form.Append("pointer ");
                return HoldsNoObject(type);
            }
            if (DefinitionOf(type) is not var (assembly, handle))
            {
                form.Append("object ");
                return type.Kind == CilTypeKind.Array;
            }
            if (!IsValue(assembly, handle))
            {
                form.Append("object ");
                return true;
            }
            if (assembly.Name == "System.Private.CoreLib")
            {
                form.Append(NumberOf(type, [])).Append(' ');
                return true;
            }
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            TypeAttributes kind = definition.Attributes & TypeAttributes.LayoutMask;
            if (kind is not (TypeAttributes.AutoLayout or TypeAttributes.SequentialLayout) || CodeTypes.IsRefStruct(assembly, handle) || ElementsIn(assembly, definition) is not null) return false;
            // The runtime takes an enum for its number, and gives a struct with one number a place behind the others.
            form.Append(CodeTypes.IsStruct(assembly, handle) ? "struct " : "enum ").Append(kind).Append(' ').Append(definition.GetLayout().PackingSize).Append(' ').Append(definition.GetLayout().Size).Append(" (");
            var context = new CilContext(type.Arguments, []);
            foreach (FieldDefinition field in definition.GetFields().Select(assembly.Metadata.GetFieldDefinition))
                if ((field.Attributes & FieldAttributes.Static) == 0 && !Add(field.DecodeSignature(assembly.Types, context))) return false;
            form.Append(") ");
            return true;
        }
    }

    /// <summary>As many bytes as a field of a type may need, or more.</summary>
    /// <param name="content">The type of the field. One without an object in it.</param>
    public long BytesIn(CilType content) => SizeOf(content, []).Bytes;

    private (long Bytes, int Multiple) SizeOf(CilType content, Dictionary<CilType, int> numbers)
    {
        content = Unmarked(content);
        if (IsStruct(content) && DefinitionOf(content) is not null) return BytesOf(content, numbers);
        return content.Kind != CilTypeKind.Primitive ? (8, 8) : content.Primitive switch
        {
            PrimitiveTypeCode.Boolean or PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte => (1, 1),
            PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 or PrimitiveTypeCode.Char => (2, 2),
            PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.Single => (4, 4),
            PrimitiveTypeCode.TypedReference => (16, 8),
            _ => (8, 8),
        };
    }

    /// <summary>As many bytes as the fields of a type need, or more, and what their place is a multiple of. More than <see cref="MostBytes"/> says only that it is more.</summary>
    private (long Bytes, int Multiple) BytesOf(CilType type, Dictionary<CilType, int> numbers)
    {
        (long, int) tooMany = (long.MaxValue / 2, 1);
        int number = NumberOf(type, numbers);
        if (_bytes.TryGetValue(number, out (long, int) known)) return known;
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack() || DefinitionOf(type) is not var (assembly, handle)) return tooMany;
        // A struct in a damaged file can have itself in a field.
        _bytes.Add(number, tooMany);
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        var context = new CilContext(type.Arguments, []);
        long bytes = 0;
        int most = 1;
        // An object has the fields of all classes below its own.
        if (!definition.BaseType.IsNil && CilMethod.TypeAt(assembly, definition.BaseType, context) is var below && DefinitionOf(below) is not null) (bytes, most) = BytesOf(below, numbers);
        FieldDefinition[] fields = [.. definition.GetFields().Select(assembly.Metadata.GetFieldDefinition).Where(static f => (f.Attributes & FieldAttributes.Static) == 0)];
        bool hasOffsets = (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
        foreach (FieldDefinition field in fields)
        {
            CilType content = field.DecodeSignature(assembly.Types, context);
            (long size, int multiple) = SizeOf(content, numbers);
            // Where .NET chooses the order, a struct begins at a multiple of eight.
            if (fields.Length > 1 && IsStruct(Unmarked(content))) multiple = Math.Max(multiple, 8);
            if (size > MostBytes || bytes > MostBytes) return tooMany;
            most = Math.Max(most, multiple);
            // Fields with offsets can lie over each other.
            bytes = hasOffsets ? Math.Max(bytes, Math.Max(field.GetOffset(), 0) + size) : Up(bytes, multiple) + size;
        }
        bytes = Math.Max(Up(bytes, most), definition.GetLayout().Size);
        // A struct without fields has one byte.
        if (bytes == 0 && CodeTypes.IsStruct(assembly, handle)) bytes = 1;
        if (ElementsIn(assembly, definition) is { } times)
        {
            if (times <= 0 || bytes > MostBytes) return tooMany;
            bytes *= times;
        }
        // The fields of these do not say so: 128, 256 and 512 bits stand at a multiple of as many, and the last one is as large as the processor has it.
        if (assembly.IsPartOfDotnet && bytes is >= 16 and <= 64) most = Math.Max(most, (int)bytes);
        if (assembly.Name == "System.Private.CoreLib" && assembly.NameOf(handle) == "System.Numerics.Vector`1") (bytes, most) = (64, 64);
        return _bytes[number] = (bytes, most);

        static long Up(long bytes, int multiple) => (bytes + multiple - 1) / multiple * multiple;
    }

    /// <summary>How often a struct has its only field: <c>[InlineArray(8)]</c>. Null when it is no such struct.</summary>
    private static int? ElementsIn(CodeAssembly assembly, TypeDefinition type)
    {
        foreach (CustomAttributeHandle attribute in type.GetCustomAttributes())
        {
            if (!assembly.IsAttributeOfDotnet(attribute, "System.Runtime.CompilerServices.InlineArrayAttribute")) continue;
            BlobReader reader = assembly.Metadata.GetBlobReader(assembly.Metadata.GetCustomAttribute(attribute).Value);
            return reader.Length >= 6 && reader.ReadUInt16() == 1 ? reader.ReadInt32() : 0;
        }
        return null;
    }

    /// <summary>Where a type is defined. Null for a number, an array and what stands for a type parameter, and for a type whose file is not there: what needs it is refused for that.</summary>
    private static (CodeAssembly Assembly, TypeDefinitionHandle Type)? DefinitionOf(CilType type)
    {
        CilType named = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        if (named is not { Kind: CilTypeKind.Named, Assembly: { } from }) return null;
        try
        {
            return from.Resolve(named.Handle);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    private static NotModeledException Refusal() => new("a type that .NET may not load");
}
