// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;
using System.Text;

namespace Diesis.Proving;

/// <summary>What a claim says about one method or two.</summary>
internal enum ClaimKind
{
    /// <summary>The method returns true.</summary>
    Holds,

    /// <summary>Two methods end in the same way: the same result, or the same exception.</summary>
    Same,

    /// <summary>The second method makes of the first one's result what the first one was given.</summary>
    Back,

    /// <summary>The first part of the input gives the first part of the output.</summary>
    FirstPart,

    /// <summary>However many rounds of an old test come one after the other, none of them fails.</summary>
    Rounds,
}

/// <summary>One thing that a claim speaks about "for every".</summary>
/// <param name="Name">Its name in the statement.</param>
/// <param name="Type">Its type in the model.</param>
/// <param name="Code">Its type in the code.</param>
internal sealed record ClaimInput(string Name, ModelType Type, CilType Code)
{
    /// <summary>Whether it is an <c>object</c> in the code, which the method tests for <see cref="Code"/>.</summary>
    public bool IsTested { get; init; }

    /// <summary>Its name as C# has it. In Lean some words have a sign around them, and what nothing reads begins with an underscore.</summary>
    public string InCode { get => field ?? CallText.Name(Name.Trim('«', '»')); init; }

    /// <summary>The name that its parameter has in the source. <see cref="InCode"/> is another one where that would hide a type. Null when there is none, or nobody here knows it.</summary>
    public string? InSource { get; init; }

    /// <summary>Its type as the code says it.</summary>
    public string Declared => IsTested ? "object" : CodeText.TypeOf(Code);

    /// <summary>A value for it, as C#.</summary>
    public string Show(object value) => IsTested ? CodeText.OfObject(value, Code) : CodeText.Of(value, Code);

    public bool IsSigned => CodeTypes.Underlying(Code) is { Kind: CilTypeKind.Primitive } type
        && type.Primitive is PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 || Code.Text == "System.Int128";
}

/// <summary>
/// A claim about compiled methods: what it says in Lean and in words, and whether it holds for given values. It is a proposal. Whether it is what an old test meant,
/// a person decides.
/// </summary>
internal sealed class MethodClaim
{
    /// <summary>No loop of a search gets more steps than this.</summary>
    private const long Steps = 50_000;

    private MethodClaim(ClaimKind kind, CodeModels models, MethodModel first, MethodModel? second, IReadOnlyList<ClaimInput> inputs, IReadOnlyList<ClaimLimit> limits, OldTestClaim? test = null, int number = 1)
    {
        Test = test;
        _number = number;
        Kind = kind;
        Models = models;
        First = first;
        Second = second;
        Inputs = inputs;
        Limits = limits;
        _runner = new ModelRunner(models);
    }

    private readonly ModelRunner _runner;

    /// <summary>For more than one claim of an old test, which one it is.</summary>
    private readonly int _number;

    /// <summary>For a claim that was read from an old test with questions to its framework, what was read.</summary>
    public OldTestClaim? Test { get; }

    /// <summary>Whether the claim is a condition of a test, and <see cref="First"/> no method that has a model of its own.</summary>
    private bool IsCondition => Test is not null || IsLambda(First.Method);

    private static bool IsLambda(CilMethod method) => method.Name.StartsWith('<');

    public ClaimKind Kind { get; }

    public CodeModels Models { get; }

    public MethodModel First { get; }

    public MethodModel? Second { get; }

    public IReadOnlyList<ClaimInput> Inputs { get; }

    /// <summary>What a person has said the inputs keep to.</summary>
    public IReadOnlyList<ClaimLimit> Limits { get; }

    /// <summary>The inputs that a person is told about: all but an object that has nothing in it, as the one that the compiler makes for lambdas.</summary>
    private IEnumerable<(ClaimInput Input, int Number)> Shown => Inputs.Select(static (x, i) => (x, i)).Where(static x => x.x.Type is not { HasParts: true, Parts.Count: 0 });

    /// <summary>Whether the statement names no method. It is then about arithmetic alone, and a proof of it says nothing about the program.</summary>
    public bool NamesNoMethod => !InLean().Says.Contains("Compiled.", StringComparison.Ordinal);

    /// <summary>The methods that the claim is about, each once.</summary>
    public IEnumerable<CilMethod> Methods => Test is not null ? CodeModels.CalledBy(First.Root).Concat(Test.Steps is { } steps ? CodeModels.CalledBy(steps.Round.Root) : []).Distinct() : Second is null || Second.Method.Equals(First.Method) ? [First.Method] : [First.Method, Second.Method];

    /// <summary>The names by which a folder with proofs asks for the models that the claim needs.</summary>
    public IEnumerable<string> Names => Methods.Select(m => CodeModels.Find(First.Method.Assembly, NameIn(m)).Contains(m) ? NameIn(m) : $"{NameIn(m)}, {m.Assembly.Name}");

    private static string NameIn(CilMethod m) => m.Name.IndexOf(">b__", StringComparison.Ordinal) is > 0 and int end && m.TypeName.EndsWith(".<>c", StringComparison.Ordinal)
        ? $"{m.TypeName[..^4]}.{m.Name[1..end]}{CodeModels.Lambda}" : CodeModels.Find(m.Assembly, $"{m.TypeName}.{m.Name}").Count == 1 ? $"{m.TypeName}.{m.Name}" : m.Display;

    /// <exception cref="NotModeledException">The claim cannot be made about these methods, and why.</exception>
    public static MethodClaim Of(ClaimKind kind, CilMethod first, CilMethod? second, string? given)
    {
        var models = new CodeModels();
        MethodModel one = ModelOf(models, first);
        MethodModel? two = second is null ? null : ModelOf(models, second);
        IReadOnlyList<ClaimInput> inputs = InputsOf(models, one, NamesOf(first, first, second));
        switch (kind)
        {
            case ClaimKind.Holds when one.Result != ModelType.Bool:
                throw new NotModeledException("the question whether a result is true that is no bool", first.Display);
            case ClaimKind.Same when !TakeTheSame(one, two!) || one.Result != two!.Result || !MeanTheSame(first.Signature.ReturnType, second!.Signature.ReturnType):
                throw new NotModeledException($"a comparison with a method that has other parameters or another result than {first.Display}", second!.Display);
            case ClaimKind.Same when !Taken(one).Select(static t => t.MayChange).SequenceEqual(Taken(two!).Select(static t => t.MayChange)):
                throw new NotModeledException($"a comparison with a method that may have changed something else than {first.Display} when it throws", second!.Display);
            // What the first one is given is a variable, so it can go everywhere. What it gives is one only when it leaves it somewhere.
            case ClaimKind.Back when one.Parameters.Count != 1 || two!.Parameters.Count != 1 || one.Result != two.Parameters[0].Type || two.Result != one.Parameters[0].Type
                || !Takes(two, Given(one), isVariable: Leaves(one).Any()) || !Takes(one, Given(two), isVariable: true, mayTakeMore: true):
                throw new NotModeledException($"the way back from {first.Display}", second!.Display);
            // A dictionary has no first elements.
            case ClaimKind.FirstPart when one.Result.Kind != ModelTypeKind.Array || !inputs.Any(static i => i.Type.Kind == ModelTypeKind.Array) || inputs.Select(static i => i.Code).Append(Given(one)).Any(static t => t is not null && CodeTypes.PairOfDictionary(t) is not null):
                throw new NotModeledException("the first part of an input or output that is no array and no list", first.Display);
        }
        return new MethodClaim(kind, models, one, two, inputs, ClaimLimit.Read(given, inputs));
    }

    /// <summary>Something that a method takes, as C# has it.</summary>
    /// <param name="Number">Its number among the parameters.</param>
    /// <param name="Code">The parameter.</param>
    /// <param name="IsRead">Whether the model has an input for it.</param>
    /// <param name="IsWritten">Whether it can have another value when the method returns.</param>
    /// <param name="MayChange">Whether it can have another value when the method ends, also with an exception. The caller finds there what was written before.</param>
    private readonly record struct Thing(int Number, CodeParameter Code, bool IsRead, bool IsWritten, bool MayChange);

    /// <summary>
    /// Whether two methods take the same, each thing at the same place, and write the same of it. The models do not say so: an <c>int</c> and a <c>uint</c> have one type there, and so have an <c>object</c> that is tested for an
    /// <c>int</c> and one that is tested for a <c>uint</c>, and a number and the place of one. And a text that nothing reads is not there at all, so the first text of one method can stand where the other has its second.
    /// </summary>
    private static bool TakeTheSame(MethodModel one, MethodModel two)
    {
        Thing[] first = Taken(one), second = Taken(two);
        bool changesNothing = !first.Concat(second).Any(static t => t.MayChange);
        return one.Parameters.Select(static p => p.Type).SequenceEqual(two.Parameters.Select(static p => p.Type)) && first.Length == second.Length
            && first.Zip(second).All(p => p.First.IsRead == p.Second.IsRead && p.First.IsWritten == p.Second.IsWritten && p.First.Code.IsTested == p.Second.Code.IsTested && MeanTheSame(p.First.Code.Type, p.Second.Code.Type)
                && (p.First.Code.Way == p.Second.Code.Way || (changesNothing && IsForReading(p.First.Code) && IsForReading(p.Second.Code))));

        // What is given with `in`, and the struct that a method is called on, are places of somebody else. As long as neither method changes anything, such a place keeps what it has, and nobody can tell it from a copy.
        static bool IsForReading(CodeParameter code) => code.Way is ParameterWay.Value or ParameterWay.In || code.IsThis;
    }

    /// <summary>All that a method takes. An object that it is called on and does not look at is none of that.</summary>
    private static Thing[] Taken(MethodModel model)
    {
        bool? mayThrow = null;
        return [.. model.Method.Parameters.Select((p, i) => new Thing(i, p, model.Inputs[i] is not null, model.Written.Contains(i), MayChange(i))).Where(static t => !t.Code.IsThis || t.IsRead || t.IsWritten)];

        bool MayChange(int number) => model.Written.Contains(number) || (model.WrittenPlaces.Any(w => w.Parameter == number) && (mayThrow ??= MayThrow(model, [])));
    }

    /// <summary>What a method leaves somewhere. What a constructor makes is a result like any other.</summary>
    private static IEnumerable<Thing> Leaves(MethodModel model) => Taken(model).Where(t => t.IsWritten && !(t.Code.IsThis && model.Method.IsConstructor));

    /// <summary>Whether a way through a method may end with an exception.</summary>
    private static bool MayThrow(MethodModel model, HashSet<CilMethod> seen)
    {
        var open = new Stack<StepPlace>([model.Root]);
        while (open.TryPop(out StepPlace? place))
        {
            switch (place.Step)
            {
                case ReturnStep or ChoiceStep or JoinStep or GoStep or NextStep: break;
                case LoopStep loop: open.Push(loop.Round); break;
                case CallStep { Function: null, Method: { } called }:
                    if (seen.Add(called) && MayThrow(CodeModels.ModelOf(called), seen)) return true;
                    break;
                // An exception, and a calculation of which nobody here knows when it fails.
                default: return true;
            }
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
        return false;
    }

    /// <summary>Whether two methods take and give the same as far as their signatures say. An object that only one of them is called on may be something that it does not look at.</summary>
    public static bool HaveOneSignature(CilMethod first, CilMethod second)
    {
        return MeanTheSame(first.Signature.ReturnType, second.Signature.ReturnType)
            && (Fit(first.Parameters, second.Parameters) || Fit([.. first.Parameters.Where(static p => !p.IsThis)], [.. second.Parameters.Where(static p => !p.IsThis)]));

        static bool Fit(IReadOnlyList<CodeParameter> one, IReadOnlyList<CodeParameter> two) => one.Count == two.Count && one.Zip(two).All(static p => p.First.IsTested == p.Second.IsTested && MeanTheSame(p.First.Type, p.Second.Type));
    }

    /// <summary>The type of what a method gives, which for one without a result is what it leaves in the only thing that it is given. Null when it gives more than one thing.</summary>
    private static CilType? Given(MethodModel model)
        => !model.Method.Signature.ReturnType.Is(PrimitiveTypeCode.Void) ? model.Written.Count == 0 ? model.Method.Signature.ReturnType : null
            : model.Written is [var only] ? model.Method.Parameters[only].Type : null;

    /// <summary>Whether a method uses one thing that it is given, and can be given this. The first method of a way back may be given more, when it does not look at it.</summary>
    /// <param name="model">The method.</param>
    /// <param name="given">The type of what it is given.</param>
    /// <param name="isVariable">Whether that is in a variable. Nothing else can be given with <c>ref</c>.</param>
    /// <param name="mayTakeMore">Whether the method may take something else that it does not look at.</param>
    private static bool Takes(MethodModel model, CilType? given, bool isVariable, bool mayTakeMore = false)
        => given is not null && TakesOne(model, mayTakeMore) is { Code: var only } one && MeanTheSame(only.Type, given) && (isVariable || only.Way is ParameterWay.Value or ParameterWay.In || (only.IsThis && !one.IsWritten));

    /// <summary>The only thing that a method looks at. Null when there is none or more than one, and for an <c>object</c> that it tests.</summary>
    private static Thing? TakesOne(MethodModel model, bool mayTakeMore) => Taken(model).Where(t => t.IsRead || (!t.IsWritten && !mayTakeMore)).ToArray() is [{ IsRead: true, Code.IsTested: false } only] ? only : null;

    /// <summary>Whether a value means the same as one of each type. An array, a list and a span with the same elements do, and so do two dictionaries with the same content.</summary>
    private static bool MeanTheSame(CilType a, CilType b)
    {
        return a.SameAs(b) || (ElementOf(a) is { } one && ElementOf(b) is { } two && MeanTheSame(one, two))
            || (CodeTypes.PairOfDictionary(a) is var (key, value) && CodeTypes.PairOfDictionary(b) is var (otherKey, otherValue) && MeanTheSame(key, otherKey) && MeanTheSame(value, otherValue));

        static CilType? ElementOf(CilType type) => type.Kind == CilTypeKind.Array ? type.Element : CodeTypes.ElementOfList(type) ?? CodeTypes.ElementOfSpan(type) ?? CodeTypes.ElementOfMemory(type);
    }

    /// <summary>The claims in an old test that asks a test framework.</summary>
    /// <exception cref="NotModeledException">The test does something that cannot be read as a claim, and what.</exception>
    public static List<MethodClaim> InTest(CilMethod test, string? given)
    {
        var claims = new List<MethodClaim>();
        foreach (OldTestClaim one in OldTest.Read(test, CodeModels.ModelOf))
        {
            // The statement is that of the test, where nothing says that a property gives the same each time or that a BigInteger stays within the limit.
            if (one.Model.HasConditions || one.Steps?.Round.HasConditions == true)
            {
                MethodModel conditioned = one.Model.HasConditions ? one.Model : one.Steps!.Round;
                throw new NotModeledException(conditioned.SteadyInterfaces.Count > 0 ? "a test that is given an object behind an interface" : MethodTranslator.WhyNotForAll(conditioned), test.Display);
            }
            var models = new CodeModels();
            foreach (CilMethod called in CodeModels.CalledBy(one.Model.Root).Concat(one.Steps is { } round ? CodeModels.CalledBy(round.Round.Root) : [])) models.Add(called);
            List<ClaimInput> inputs = [.. one.Model.Parameters.Select((p, i) => new ClaimInput(one.Definition.Parameters[i].Name, p.Type, one.Types[i]))];
            if (one.Steps is { } steps) inputs.Add(new ClaimInput(LeanNames.Fresh("rounds", false, [.. inputs.Select(static i => i.Name)]), ModelType.ArrayOf(steps.Round.Parameters[1].Type), steps.Drawn is [var only] ? only : test.Signature.ReturnType));
            claims.Add(new MethodClaim(one.Steps is null ? ClaimKind.Holds : ClaimKind.Rounds, models, one.Model, null, inputs, [.. ClaimLimit.Read(one.Limits, inputs), .. ClaimLimit.Read(given, inputs)], one, claims.Count + 1));
        }
        return claims;
    }

    private static MethodModel ModelOf(CodeModels models, CilMethod method)
    {
        // A condition is written out in the statement, where nothing would ask for different places.
        if (IsLambda(method)) models.Add(method);
        else models.AddWithCondition(method);
        return models.Methods.First(m => m.Model.Method.Equals(method)).Model;
    }

    private static List<ClaimInput> InputsOf(CodeModels models, MethodModel model, string[] names)
    {
        // The names of the model, so that the statement and the model speak of the same.
        LeanDefinition definition = DefinitionOf(models, model);
        (CodeParameter Code, string Name)[] codes = [.. model.Method.Parameters.Zip(names).Where((_, i) => model.Inputs[i] is not null)];
        return [.. model.Parameters.Select((p, i) => new ClaimInput(definition.Parameters[i].Name, p.Type, codes[i].Code.Type) { IsTested = codes[i].Code.IsTested, InSource = codes[i].Code.IsThis ? null : codes[i].Code.Name })
            // The condition of a test has the variables of the test, and not those of the lambda.
            .Select((input, i) => IsLambda(model.Method) ? input : input with { InCode = codes[i].Name })];
    }

    private static LeanDefinition DefinitionOf(CodeModels models, MethodModel model)
    {
        string name = LeanNames.Of(model.Method);
        return models.Definitions.First(d => d.Name == name);
    }

    // ---- with values ----------------------------------------------------------------------

    /// <summary>Whether the values keep to what the claim presupposes.</summary>
    public bool IsMeant(object[] values) => Limits.All(l => l.Holds(values));

    /// <summary>What is wrong with the claim for these values, in words, or null when it holds for them or nobody can say within the steps of a search.</summary>
    public string? Breaks(object[] values)
    {
        ModelEnd one = _runner.Follow(First, Kind == ClaimKind.Rounds ? values[..^1] : values, Steps);
        if (!one.Ended) return null;
        switch (Kind)
        {
            case ClaimKind.Rounds:
            {
                object[] rounds = (object[])values[^1];
                for (int i = 0; ; i++)
                {
                    string at = i == 0 ? "before the first round" : $"in round {i}";
                    if (!one.Ended) return null;
                    if (one.Exception == TestCode.Fails) return $"fails {at}";
                    if (one.Exception is { } broken) return $"throws {broken} {at}";
                    if (i == rounds.Length) return null;
                    one = _runner.Follow(Test!.Steps!.Round, [one.Result!, rounds[i]], Steps);
                }
            }
            case ClaimKind.Holds:
                return one.Exception is { } thrown ? $"throws {thrown}" : one.Result is true ? null : LeftIn is { } written ? $"leaves false in {written}" : "returns false";
            case ClaimKind.Same:
            {
                ModelEnd two = _runner.Follow(Second!, values, Steps);
                return !two.Ended || Same(one, two) ? null : $"{Ends(one, First)}, but {Second!.Method.Name} {Ends(two, Second)}";
            }
            case ClaimKind.Back:
            {
                if (one.Exception is not null) return Ends(one, First);
                ModelEnd two = _runner.Follow(Second!, [one.Result!], Steps);
                return !two.Ended || (two.Exception is null && ModelRunner.Text(two.Result) == ModelRunner.Text(values[0])) ? null
                    : $"{Ends(one, First)}, and {Second!.Method.Name} of that {Ends(two, Second)}";
            }
            default:
            {
                if (one.Exception is not null) return null;
                object[] all = (object[])one.Result!;
                int longest = Inputs.Select((x, i) => x.Type.Kind == ModelTypeKind.Array ? ((object[])values[i]).Length : 0).Max();
                foreach (int n in Beginnings(longest))
                {
                    object[] shorter = [.. values.Select((v, i) => Inputs[i].Type.Kind == ModelTypeKind.Array ? (object)((object[])v).Take(n).ToArray() : v)];
                    ModelEnd part = _runner.Follow(First, shorter, Steps);
                    if (part.Result is not object[] beginning) continue;
                    if (beginning.Length > all.Length) return $"{(LeftIn is { } grown ? $"leaves in {grown}" : "gives")} {beginning.Length} elements for the first {n} of the input, and {all.Length} for the whole";
                    for (int i = 0; i < beginning.Length; i++)
                        if (ModelRunner.Text(beginning[i]) != ModelRunner.Text(all[i]))
                            return $"{(LeftIn is null ? "gives" : "leaves")} {CodeText.Of(beginning[i], ElementOfResult())} at [{i}]{(LeftIn is { } place ? $" of {place}" : "")} when only the first {n} of the input are there, and {CodeText.Of(all[i], ElementOfResult())} with the whole input";
                }
                return null;
            }
        }
    }

    /// <summary>The lengths at which the input is cut off: all of a short one, and some of a long one, as each means to run the method again.</summary>
    private static IEnumerable<int> Beginnings(int longest)
    {
        const int All = 48, Some = 9;
        return longest <= All ? Enumerable.Range(0, longest) : Enumerable.Range(0, Some).Select(i => i * longest / Some).Append(longest - 1);
    }

    /// <summary>For a method that returns nothing and leaves one thing somewhere, the name of that. What the model gives is then no result of the method.</summary>
    private string? LeftIn => !First.Method.IsConstructor && First.Method.Signature.ReturnType.Is(PrimitiveTypeCode.Void) && First.Written is [var only] ? NamesIn(First)[only] : null;

    private CilType? ElementOfResult() => Given(First) is { } given ? CodeText.ElementOf(given) ?? given : null;

    private static bool Same(ModelEnd a, ModelEnd b) => a.Exception == b.Exception && (a.Exception is not null || ModelRunner.Text(a.Result) == ModelRunner.Text(b.Result));

    /// <summary>What a method does in the end: what it gives, and what it leaves where.</summary>
    private string Ends(ModelEnd end, MethodModel model)
    {
        if (end.Exception is { } thrown) return $"throws {thrown}";
        if (end.Result is not { } all) return "returns";
        CilType returns = model.Method.Signature.ReturnType;
        (CilType Type, string? Name)[] parts =
        [
            .. returns.Is(PrimitiveTypeCode.Void) ? Array.Empty<(CilType, string?)>() : [(returns, null)],
            .. model.Written.Select(n => model.Method.Parameters[n] is { IsThis: true } made && model.Method.IsConstructor ? (made.Type, (string?)null) : (model.Method.Parameters[n].Type, NamesIn(model)[n])),
        ];
        object[] values = parts.Length == 1 ? [all] : (object[])all;
        return string.Join(" and ", parts.Zip(values, static (p, v) => p.Name is null ? $"gives {CodeText.Of(v, p.Type)}" : $"leaves {CodeText.Of(v, p.Type)} in {p.Name}"));
    }

    // ---- names ----------------------------------------------------------------------------

    /// <summary>The names of the parameters as C# has them. An object that a method is called on has none, and in a file that no C# compiler has written another one can be missing.</summary>
    /// <param name="method">The method.</param>
    /// <param name="first">The first method of the claim.</param>
    /// <param name="second">The second one, when there is one.</param>
    private static string[] NamesOf(CilMethod method, CilMethod first, CilMethod? second)
    {
        // No variable may be called like these, as the claim has something else with that name.
        string[] taken = TakenNames(first, second);
        HashSet<string> used = [.. method.Parameters.Where(static p => !p.IsThis).Select(static p => p.Name ?? ""), .. taken, .. TypeNames(first, second)];
        return [.. method.Parameters.Select((p, i) => !p.IsThis && p.Name is { Length: > 0 } name && !taken.Contains(name) ? CallText.Name(name) : Free(p.IsThis ? "self" : p.Name is { Length: > 0 } other ? other : $"argument{i + 1}", used))];
    }

    /// <summary>A name for something that has none in C#. It is new: a variable with the name of a type would hide that.</summary>
    private static string Free(string name, HashSet<string> used)
    {
        while (!used.Add(name)) name += "_";
        return name;
    }

    private static IEnumerable<string> TypeNames(CilMethod first, CilMethod? second) => new[] { first, second }.OfType<CilMethod>().SelectMany(CallText.NamesOfTypes);

    /// <summary>With what a static call, or one of .NET in an example, begins. A variable with the same name would hide the class from it.</summary>
    private static string[] TakenNames(CilMethod first, CilMethod? second) => [.. new[] { "System", CallText.BeginningOf(first), second is null ? null : CallText.BeginningOf(second) }.OfType<string>().Distinct()];

    private string[] NamesOf(MethodModel model) => NamesOf(model.Method, First.Method, Second?.Method);

    /// <summary>The names by which the claim speaks of the parameters of one of its methods. When two are compared, those of the first one stand for what both are given.</summary>
    private string[] NamesIn(MethodModel model)
    {
        string[] names = NamesOf(model);
        if (model != Second || Kind != ClaimKind.Same) return names;
        string[] said = NamesOf(First);
        foreach ((Thing first, Thing second) in Taken(First).Zip(Taken(model))) names[second.Number] = said[first.Number];
        return names;
    }

    /// <summary>A parameter in the brackets of a call.</summary>
    private static string InPlace(CodeParameter code, string name) => code.IsThis ? name : code.Way switch { ParameterWay.Ref => "ref " + name, ParameterWay.Out => "out " + name, ParameterWay.In => "in " + name, _ => name };

    // ---- in Lean --------------------------------------------------------------------------

    /// <summary>The name of the theorem.</summary>
    public string Theorem => Kind switch
    {
        ClaimKind.Holds or ClaimKind.Rounds => $"{NameOf(First)}_holds{(_number == 1 ? "" : _number)}",
        ClaimKind.Same => $"{NameOf(First)}_same_as_{NameOf(Second!)}",
        ClaimKind.Back => $"{NameOf(First)}_and_back",
        _ => $"{NameOf(First)}_of_first_part",
    };

    private static string NameOf(MethodModel model)
    {
        string name = string.Concat(model.Method.Name.Where(static c => char.IsAsciiLetterOrDigit(c) || c is '_'));
        // The compiler calls a lambda <Test>b__3_0.
        int lambda = model.Method.Name.IndexOf(">b__", StringComparison.Ordinal);
        return lambda < 0 ? name : model.Method.Name[1..lambda];
    }

    /// <summary>
    /// Whether the claim is written out in the statement. A lambda has a name that the compiler gives it, and which another lambda has after the next change of the
    /// file, so the statement has its content instead and names only what it calls.
    /// </summary>
    public bool IsWrittenOut => Test is not null || Kind == ClaimKind.Holds && IsLambda(First.Method) && !Models.Definitions.Any(d => LeanNames.IsPartOf(d.Name, LeanNames.Of(First.Method)));

    /// <summary>What the theorem says, without its name: the variables, what is presupposed, and the claim.</summary>
    public (string Before, string Says) InLean()
    {
        string inputs = string.Concat((IsWrittenOut ? Shown.Select(static x => x.Input) : Inputs).Select(i => $" ({i.Name} : {(IsRounds(i) ? $"List {Bracketed(LeanSyntax.TypeOf(i.Type.Element!).Write())}" : LeanSyntax.TypeOf(i.Type).Write())})"));
        if (Kind == ClaimKind.FirstPart) inputs += " (n : Nat)";
        string[] presupposed =
        [
            // No array of .NET is longer.
            .. Inputs.Where(i => i.Type.Kind == ModelTypeKind.Array && !IsRounds(i)).Select(static i => $"{i.Name}.size < 2147483648"),
            // And no text either. That matters only where a method asks how long it is.
            .. AsksForLength ? Inputs.Where(static i => i.Type == ModelType.Characters).Select(static i => $"{i.Name}.units.size < 2147483648") : [],
            // And no list, so there are not more rounds than that when one grows.
            .. Kind == ClaimKind.Rounds && HasArray(First.Result) ? [$"{Inputs[^1].Name}.length < 2147483648"] : (string[])[],
            .. Limits.Select(static l => l.InLean()),
        ];
        string before = inputs + string.Concat(presupposed.Select(static (p, i) => $" (given{i + 1} : {p})").Concat(AllConditions.Select(c => $" ({NameOf(c)} : {c.InLean.Write()["Dotnet.".Length..]})")));
        string one = Call(First), other = Second is null ? "" : Call(Second), all = string.Concat(Inputs.Select(static i => " " + i.Name));
        string says = Kind switch
        {
            ClaimKind.Rounds => $"(({Test!.Definition.Body.Write(5)} : Outcome {Bracketed(LeanSyntax.TypeOf(First.Result).Write())}).bind fun start =>\n      afterCalls (fun{Test.Steps!.Definition.WriteParameters()} =>\n       ({Test.Steps.Definition.Body.Write(8)} : Outcome {Bracketed(LeanSyntax.TypeOf(First.Result).Write())})) start {Inputs[^1].Name}).returns fun _ => True",
            ClaimKind.Holds when IsWrittenOut => $"({(Test?.Definition ?? DefinitionOf(Models, First)).Body.Write(5)} : Outcome Bool) = .value true",
            ClaimKind.Holds => $"{one}{all}{Conditions(First)} = .value true",
            ClaimKind.Same => $"{one}{all}{Conditions(First)} = {other}{all}{Conditions(Second!)}",
            // Each of the two is given one thing only.
            ClaimKind.Back => $"({one}{all}{Conditions(First)}).bind {(!Second!.HasConditions ? other : $"(fun r => {other} r{Conditions(Second)})")} = .value{all}",
            _ => $"({one}{string.Concat(Inputs.Select(static i => i.Type.Kind == ModelTypeKind.Array ? $" ({i.Name}.extract 0 n)" : " " + i.Name))}{Conditions(First)}).ifReturns fun r => ({one}{all}{Conditions(First)}).ifReturns fun q => r.toList <+: q.toList",
        };
        return (before, says);
    }

    /// <summary>Whether a text is among the inputs, alone or as a part of one.</summary>
    public bool HasTexts => Inputs.Any(static i => HasText(i.Type));

    private static bool HasText(ModelType type) => type == ModelType.Characters || type.Parts.Any(static p => HasText(p.Type));

    private bool AsksForLength => Models.Methods.Select(static m => m.Model).Append(First).Concat(Test?.Steps is { } steps ? [steps.Round] : []).Distinct()
        .Any(static m => ClaimSearch.ValuesIn(m.Root).Any(static v => v.Operation == ModelOperation.Units));

    private static string Call(MethodModel model) => LeanNames.Of(model.Method) + (model.HasConditions ? LeanNames.When : "");

    /// <summary>What has to be true of a call of these methods, each once.</summary>
    private ModelCondition[] AllConditions => [.. new[] { First, Second }.OfType<MethodModel>().SelectMany(static m => m.Conditions()).Distinct()];

    private string NameOf(ModelCondition condition) => condition.Name + (Array.IndexOf([.. AllConditions.Where(c => c.Name == condition.Name)], condition) + 1);

    /// <summary>The names of the conditions that a call of this method asks for.</summary>
    private string Conditions(MethodModel model) => string.Concat(model.Conditions().Select(c => " " + NameOf(c)));

    private static bool HasArray(ModelType type) => type.Kind == ModelTypeKind.Array || type.Parts.Any(static p => HasArray(p.Type));

    private bool IsRounds(ClaimInput input) => Kind == ClaimKind.Rounds && input == Inputs[^1];

    private static string Bracketed(string type) => type.Contains(' ', StringComparison.Ordinal) ? $"({type})" : type;

    // ---- in words -------------------------------------------------------------------------

    /// <summary>The claim as a sentence about C#.</summary>
    public string InWords()
    {
        string one = IsCondition ? NameOf(First) : CallOf(First), left = Leaves(First).Any() ? $"what {one} leaves" : one;
        bool isInWords = !IsCondition && InCode(First) is null;
        // A sentence begins with a capital letter, and C# stays as it is: `shop.IsFree()` and `Shop.IsFree()` are two methods.
        (string says, bool beginsWithWords) = Kind switch
        {
            ClaimKind.Rounds => ($"{NameOf(First)} never fails, however many rounds it makes and whatever they draw{(RulesInWords() is { Length: > 0 } rules ? ". After each round: " + rules : "")}", false),
            ClaimKind.Holds when IsCondition => (ConditionText.Of(First) is { } condition ? $"{condition}  (the condition in {NameOf(First)})" : $"the condition in {NameOf(First)} is true", false),
            ClaimKind.Holds => (LeftIn is { } place ? $"{one} leaves true in {place}" : $"{one} returns true", isInWords),
            ClaimKind.Same => ($"{one} gives the same as {CallOf(Second!)}, or throws the same exception", isInWords),
            ClaimKind.Back when !Leaves(First).Any() && !Leaves(Second!).Any() => WayBack(),
            ClaimKind.Back => ($"{CallText.NameOf(Second!.Method)} makes {Inputs[0].InCode} again of {left}", false),
            _ when LeftIn is { } place => ($"what {one} leaves in {place} for the first n elements is how what it leaves there for the whole input begins, unless one of the two calls throws", true),
            _ => ($"what {one} gives for the first n elements is how its result for the whole input begins, unless one of the two calls throws", true),
        };
        string every = string.Join(", ", IsCondition ? Shown.Where(x => !IsRounds(x.Input)).Select(static x => $"{x.Input.Declared} {x.Input.InCode}")
            : Taken(First).Where(static t => t.IsRead || !t.IsWritten).Select(t => $"{DeclaredOf(t.Code)} {NamesIn(First)[t.Number]}"));
        // A claim about two things that are only written has no inputs, and still asks that they are not one place.
        string limits = string.Join(" and ", Limits.Select(static l => l.InWords())), conditions = string.Join(", and ", new[] { First, Second }.OfType<MethodModel>().SelectMany(ConditionsInWords).Distinct());
        string before = (every.Length == 0 ? "" : $"For every {every}") + (limits.Length == 0 ? "" : $" with {limits}");
        before += conditions.Length == 0 ? "" : before.Length == 0 ? $"Where {conditions}" : $", where {conditions}";
        return $"{(before.Length > 0 ? $"{before}: {says}" : beginsWithWords ? char.ToUpperInvariant(says[0]) + says[1..] : says)}.{Beside()}";
    }

    /// <summary>The conditions of a method with the names that the claim has for its parameters. Two parameters can have one name in the theorem: the object that a method is called on is <c>self</c> there, and a parameter can be that, too.</summary>
    private IEnumerable<string> ConditionsInWords(MethodModel model)
        => model.DifferentPlaces(IsCondition ? null : NamesIn(model)).Select(static p => new ModelCondition(ConditionKind.DifferentPlaces, p.First, p.Second)).Concat(model.Conditions().Where(static c => c.Kind != ConditionKind.DifferentPlaces)).Select(static c => c.InWords());

    /// <summary>How the second method gives back what the first one was given, and whether that begins with words and not with C#. Where it needs a variable, or words, the result of the first one has a name.</summary>
    private (string Says, bool BeginsWithWords) WayBack()
    {
        CilMethod way = Second!.Method;
        string back = $"gives {Inputs[0].InCode} back";
        CodeParameter takes = TakesOne(Second, mayTakeMore: false)!.Value.Code;
        // `in` takes the result of a call, too. But C# takes another method with the same name then, when that one asks for the value.
        if (takes.Way == ParameterWay.Value || takes.IsThis)
            if (InCode(First) is { } one && Becomes(Given(First)!, takes.Type, CallText.ChoiceOf(way)) && CallText.Of(way, [.. way.Parameters.Select(_ => one)], ChangesObject(Second)) is { } nested) return ($"{nested} {back}", false);
        string result = Free("result", [.. NamesOf(First), .. TypeNames(First.Method, way)]);
        string[] given = [.. way.Parameters.Select(p => InPlace(p, result))];
        string? call = Becomes(Given(First)!, takes.Type, CallText.ChoiceOf(way)) ? CallText.Of(way, given, ChangesObject(Second)) : null;
        return ($"{call ?? CallText.InWords(way, given)} {back}, where {result} is what {CallOf(First)} gives", call is null);
    }

    /// <summary>What else has to be said, so that the sentence is true of C#: where the other method has another type, what is not said about an exception, and that a method can be overridden.</summary>
    private string Beside()
    {
        if (IsCondition) return "";
        var said = new StringBuilder();
        if (Kind == ClaimKind.Same)
        {
            Thing[] first = Taken(First), second = Taken(Second!);
            string[] others = [.. first.Zip(second).Where(static p => !p.First.Code.Type.SameAs(p.Second.Code.Type)).Select(p => $"{NamesIn(First)[p.First.Number]} as {CodeText.TypeOf(p.Second.Code.Type)}")];
            if (others.Length > 0) said.Append(CultureInfo.InvariantCulture, $" {CallText.NameOf(Second!.Method)} takes {string.Join(" and ", others)} with the same content.");
            if (!First.Method.Signature.ReturnType.SameAs(Second!.Method.Signature.ReturnType)) said.Append(CultureInfo.InvariantCulture, $" Its result is {CodeText.TypeOf(Second.Method.Signature.ReturnType)} with the same content.");
            string[] changed = [.. Leaves(First).Select(t => NamesIn(First)[t.Number])];
            if (changed.Length > 0) said.Append(CultureInfo.InvariantCulture, $" What they leave in {string.Join(" and ", changed)} is the same, too.");
            // Both can be somewhere else in their work when they throw.
            string[] open = [.. first.Where(static t => t.MayChange && (!t.Code.IsThis || t.IsRead)).Select(t => NamesIn(First)[t.Number])];
            if (open.Length > 0 && MayThrow(First, []) && MayThrow(Second, [])) said.Append(CultureInfo.InvariantCulture, $" Nothing is said of what is in {string.Join(" and ", open)} after an exception.");
        }
        else if (Kind == ClaimKind.Back && Given(First) is { } gives && TakesOne(Second!, mayTakeMore: false) is { Code.Type: var takes } && Given(Second!) is { } back)
        {
            if (!gives.SameAs(takes)) said.Append(CultureInfo.InvariantCulture, $" {CallText.NameOf(Second!.Method)} takes that as {CodeText.TypeOf(takes)} with the same content.");
            if (!back.SameAs(Inputs[0].Code)) said.Append(CultureInfo.InvariantCulture, $" What comes back is {CodeText.TypeOf(back)} with the same content.");
        }
        foreach (string name in new[] { First, Second }.OfType<MethodModel>().Where(static m => m.Method.IsOverridable).Select(static m => CallText.NameOf(m.Method)).Distinct())
            said.Append(CultureInfo.InvariantCulture, $" This is about {name} itself, and not about a method that another class has in its place.");
        return said.ToString();
    }

    private static string DeclaredOf(CodeParameter code) => code.IsTested ? "object" : CodeText.TypeOf(code.Type);

    /// <summary>A call of a method with the names of what it is given, in C# or in words.</summary>
    private string CallOf(MethodModel model) => InCode(model) ?? CallText.InWords(model.Method, [.. model.Method.Parameters.Zip(NamesIn(model), InPlace)]);

    /// <summary>The same when it is C#. The variables have the types of the first method, so for the second one it is that only when C# makes the one type into the other.</summary>
    private string? InCode(MethodModel model)
        => model == Second && Kind == ClaimKind.Same && !Taken(First).Zip(Taken(model)).All(p => Becomes(p.First.Code.Type, p.Second.Code.Type, CallText.ChoiceOf(model.Method))) ? null
            : CallText.Of(model.Method, [.. model.Method.Parameters.Zip(NamesIn(model), InPlace)], ChangesObject(model));

    /// <summary>Whether something may be different in the object that a method is called on, when it ends.</summary>
    private static bool ChangesObject(MethodModel model) => Taken(model).Any(static t => t.Code.IsThis && t.MayChange);

    /// <summary>Whether a variable of one type can be given for a parameter of another one in C#. Where C# goes by the types, they have to be the same.</summary>
    internal static bool Becomes(CilType from, CilType to, Choice choice)
    {
        if (from.SameAs(to)) return true;
        if (choice != Choice.ByName) return false;
        if (CodeTypes.PairOfDictionary(from) is var (key, value)) return CodeTypes.PairOfDictionary(to) is var (otherKey, otherValue) && key.SameAs(otherKey) && value.SameAs(otherValue) && to.Element!.Text == Collections + "IDictionary`2";
        if (to.Kind != CilTypeKind.Generic || to.Arguments is not [var element]) return false;
        bool isReadOnly = to.Element!.Text is "System.ReadOnlySpan`1" or "System.ReadOnlyMemory`1";
        return from.Kind == CilTypeKind.Array ? from.Element!.SameAs(element) && (isReadOnly || to.Element.Text is "System.Span`1" or "System.Memory`1" || IsSequence(to))
            : from.Kind == CilTypeKind.Generic && from.Arguments is [var other] && other.SameAs(element) && from.Element!.Text switch
            {
                "System.Span`1" => to.Element.Text == "System.ReadOnlySpan`1",
                "System.Memory`1" => to.Element.Text == "System.ReadOnlyMemory`1",
                Collections + "List`1" => IsSequence(to),
                _ => false,
            };

        static bool IsSequence(CilType type) => type.Element!.Text is Collections + "IEnumerable`1" or Collections + "IReadOnlyCollection`1" or Collections + "IReadOnlyList`1" or Collections + "ICollection`1" or Collections + "IList`1";
    }

    private const string Collections = "System.Collections.Generic.";

    /// <summary>What a round asks about what it leaves, as C#.</summary>
    private string RulesInWords() => string.Join(" && ", Test!.Steps!.Rules.Select(static r => ConditionText.Of(r)).OfType<string>());

    /// <summary>The calls that a test makes for these values, before and in its rounds.</summary>
    private List<string> CallsIn(object[] values)
    {
        var calls = new List<string>();
        _runner.Called = (call, given) =>
        {
            string[] said = [.. given.Select((v, i) => call.Parameters[i].IsThis ? CodeTypes.OfThis(call) == Test!.Steps!.Round.Parameters[0].Type ? Test.Steps.Round.Parameters[0].Name ?? "" : "" : call.Parameters[i].IsTested ? CodeText.OfObject(v, call.Parameters[i].Type) : CodeText.Of(v, call.Parameters[i].Type))];
            calls.Add(ConditionText.Call(call, said) ?? CallText.InWords(call, [.. said.Select(static s => s.Length == 0 ? "an object" : s)]));
        };
        ModelEnd end = _runner.Follow(First, values[..^1], Steps);
        foreach (object round in (object[])values[^1])
            if (end is { Ended: true, Exception: null }) end = _runner.Follow(Test!.Steps!.Round, [end.Result!, round], Steps);
        _runner.Called = null;
        return calls;
    }

    /// <summary>The call that fails for these values, as a line of C#, and what it does.</summary>
    public string Example(object[] values, string wrong)
    {
        if (Kind == ClaimKind.Rounds)
        {
            string before = string.Concat(Shown.Where(x => !IsRounds(x.Input)).Select(x => $"{x.Input.InCode} = {x.Input.Show(values[x.Number])}, "));
            return $"{before}{NameOf(First)} {wrong}, after these calls: {string.Join("; ", CallsIn(values))}";
        }
        if (IsCondition) return $"{string.Join(", ", Shown.Select(x => $"{x.Input.InCode} = {x.Input.Show(values[x.Number])}"))}: the condition in {NameOf(First)} {wrong}";
        // What is given with `ref`, and what the method changes, needs a variable.
        var variables = new StringBuilder();
        string[] given = [.. First.Method.Parameters.Select((p, i) => InPlace(p, NamesIn(First)[i]))];
        int next = 0;
        bool byTypes = CallText.ChoiceOf(First.Method) == Choice.ByTypes;
        foreach (Thing thing in Taken(First))
        {
            string value = thing.IsRead ? Inputs[next].Show(values[next++]) : "default", declared = DeclaredOf(thing.Code);
            if (thing.Code.Way == ParameterWay.Out) given[thing.Number] = $"out {declared} {NamesIn(First)[thing.Number]}";
            else if (thing.IsWritten || (!thing.Code.IsThis && thing.Code.Way != ParameterWay.Value)) variables.Append(First.Method.IsConstructor && thing.Code.IsThis ? "" : $"{declared} {NamesIn(First)[thing.Number]} = {value}; ");
            else given[thing.Number] = byTypes && !thing.Code.IsThis ? CodeText.WithType(value, declared) : value;
        }
        return $"{variables}{CallText.Of(First.Method, given, ChangesObject(First)) ?? CallText.InWords(First.Method, given)} {wrong}";
    }
}
