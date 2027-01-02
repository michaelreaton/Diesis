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
/// <param name="Name">Its name in the statement and in the example.</param>
/// <param name="Type">Its type in the model.</param>
/// <param name="Code">Its type in the code.</param>
internal sealed record ClaimInput(string Name, ModelType Type, CilType Code)
{
    /// <summary>Whether it is an <c>object</c> in the code, which the method tests for <see cref="Code"/>.</summary>
    public bool IsTested { get; init; }

    /// <summary>Its type as the code says it.</summary>
    public string Declared => IsTested ? "object" : Code.Text;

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
        IReadOnlyList<ClaimInput> inputs = InputsOf(models, one);
        switch (kind)
        {
            case ClaimKind.Holds when one.Result != ModelType.Bool:
                throw new NotModeledException("the question whether a result is true that is no bool", first.Display);
            case ClaimKind.Same when !TakeTheSame(one, two!) || one.Result != two!.Result || !MeanTheSame(first.Signature.ReturnType, second!.Signature.ReturnType):
                throw new NotModeledException($"a comparison with a method that has other parameters or another result than {first.Display}", second!.Display);
            case ClaimKind.Back when one.Parameters.Count != 1 || two!.Parameters.Count != 1 || one.Result != two.Parameters[0].Type || two.Result != one.Parameters[0].Type || !Takes(two, Given(one)) || !Takes(one, Given(two), mayTakeMore: true):
                throw new NotModeledException($"the way back from {first.Display}", second!.Display);
            case ClaimKind.FirstPart when one.Result.Kind != ModelTypeKind.Array || !inputs.Any(static i => i.Type.Kind == ModelTypeKind.Array):
                throw new NotModeledException("the first part of an input or output that is no array and no list", first.Display);
        }
        return new MethodClaim(kind, models, one, two, inputs, ClaimLimit.Read(given, inputs));
    }

    /// <summary>
    /// Whether two methods take the same, each thing at the same place, and write the same of it. The models do not say so: an <c>int</c> and a <c>uint</c> have one type there, and so have an <c>object</c> that is tested for an
    /// <c>int</c> and one that is tested for a <c>uint</c>. And a text that nothing reads is not there at all, so the first text of one method can stand where the other has its second.
    /// </summary>
    private static bool TakeTheSame(MethodModel one, MethodModel two)
    {
        (CodeParameter Code, bool IsRead, bool IsWritten)[] first = Taken(one), second = Taken(two);
        return one.Parameters.Select(static p => p.Type).SequenceEqual(two.Parameters.Select(static p => p.Type)) && first.Length == second.Length
            && first.Zip(second).All(static p => p.First.IsRead == p.Second.IsRead && p.First.IsWritten == p.Second.IsWritten && p.First.Code.IsTested == p.Second.Code.IsTested && MeanTheSame(p.First.Code.Type, p.Second.Code.Type));
    }

    /// <summary>All that a method takes, as C# has it. An object that it is called on and does not look at is none of that.</summary>
    private static (CodeParameter Code, bool IsRead, bool IsWritten)[] Taken(MethodModel model)
        => [.. model.Method.Parameters.Select((p, i) => (Code: p, IsRead: model.Inputs[i] is not null, IsWritten: model.Written.Contains(i))).Where(static p => !p.Code.IsThis || p.IsRead || p.IsWritten)];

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
    private static bool Takes(MethodModel model, CilType? given, bool mayTakeMore = false)
        => given is not null && Taken(model).Where(p => p.IsRead || (!p.IsWritten && !mayTakeMore)).ToArray() is [{ IsRead: true, Code.IsTested: false } only] && MeanTheSame(only.Code.Type, given);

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

    private static List<ClaimInput> InputsOf(CodeModels models, MethodModel model)
    {
        // The names of the model, so that the statement and the model speak of the same.
        LeanDefinition definition = DefinitionOf(models, model);
        CodeParameter[] codes = [.. model.Method.Parameters.Where((_, i) => model.Inputs[i] is not null)];
        return [.. model.Parameters.Select((p, i) => new ClaimInput(definition.Parameters[i].Name, p.Type, codes[i].Type) { IsTested = codes[i].IsTested })];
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
                return one.Exception is { } thrown ? $"throws {thrown}" : one.Result is true ? null : "returns false";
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
                    if (beginning.Length > all.Length) return $"gives {beginning.Length} elements for the first {n} of the input, and {all.Length} for the whole";
                    for (int i = 0; i < beginning.Length; i++)
                        if (ModelRunner.Text(beginning[i]) != ModelRunner.Text(all[i]))
                            return $"gives {CodeText.Of(beginning[i], ElementOfResult())} at [{i}] when only the first {n} of the input are there, and {CodeText.Of(all[i], ElementOfResult())} with the whole input";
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

    private CilType ElementOfResult() => CodeText.ElementOf(First.Method.Signature.ReturnType) ?? First.Method.Signature.ReturnType;

    private static bool Same(ModelEnd a, ModelEnd b) => a.Exception == b.Exception && (a.Exception is not null || ModelRunner.Text(a.Result) == ModelRunner.Text(b.Result));

    private static string Ends(ModelEnd end, MethodModel model)
        => end.Exception is { } thrown ? $"throws {thrown}" : end.Result is null ? "returns" : $"gives {CodeText.Of(end.Result, model.Written.Count == 0 ? model.Method.Signature.ReturnType : null)}";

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
        string of = CallOf(static (input, _) => input.Name, static p => p.Name ?? "_"), one = Name(First) + of, left = First.Written.Count == 0 ? one : $"what {one} leaves";
        string says = Kind switch
        {
            ClaimKind.Rounds => $"{NameOf(First)} never fails, however many rounds it makes and whatever they draw{(RulesInWords() is { Length: > 0 } rules ? ". After each round: " + rules : "")}",
            ClaimKind.Holds when IsCondition => ConditionText.Of(First) is { } condition ? $"{condition}  (the condition in {NameOf(First)})" : $"the condition in {NameOf(First)} is true",
            ClaimKind.Holds => $"{one} returns true",
            ClaimKind.Same => $"{one} gives the same as {Name(Second!)}{of}, or throws the same exception",
            ClaimKind.Back when First.Written.Count == 0 && Second!.Written.Count == 0 => $"{Name(Second)}({one}) gives {Inputs[0].Name} back",
            ClaimKind.Back => $"{Name(Second!)} makes {Inputs[0].Name} again of {left}",
            _ => $"what {one} gives for the first n elements is how its result for the whole input begins, unless one of the two calls throws",
        };
        string every = string.Join(", ", IsCondition ? Shown.Where(x => !IsRounds(x.Input)).Select(static x => $"{x.Input.Declared} {x.Input.Name}")
            : InOrder(static (input, _) => $"{input.Declared} {input.Name}", static p => p.IsWritten ? "" : $"{p.Code.Type.Text} {p.Code.Name}").Where(static x => x.Length > 0));
        return $"{(every.Length == 0 ? "" : $"For every {every}{(Limits.Count == 0 ? "" : " with " + string.Join(" and ", Limits.Select(static l => l.Text)))}{(AllConditions.Length == 0 ? "" : ", where " + string.Join(", and ", AllConditions.Select(static c => c.InWords())))}: ")}{says}.{Beside()}";
    }

    /// <summary>What else has to be said, so that the sentence is true of C#: where the other method has another type, and that a method can be overridden.</summary>
    private string Beside()
    {
        if (IsCondition) return "";
        var said = new StringBuilder();
        if (Kind == ClaimKind.Same)
        {
            string[] others = [.. Taken(First).Zip(Taken(Second!)).Where(static p => !p.First.Code.Type.SameAs(p.Second.Code.Type)).Select(static p => $"{p.First.Code.Name} as {p.Second.Code.Type.Text}")];
            if (others.Length > 0) said.Append(CultureInfo.InvariantCulture, $" {Name(Second!)} takes {string.Join(" and ", others)} with the same content.");
            if (!First.Method.Signature.ReturnType.SameAs(Second!.Method.Signature.ReturnType)) said.Append(CultureInfo.InvariantCulture, $" Its result is {Second.Method.Signature.ReturnType.Text} with the same content.");
        }
        foreach (string name in new[] { First, Second }.OfType<MethodModel>().Where(static m => m.Method.IsOverridable).Select(Name).Distinct())
            said.Append(CultureInfo.InvariantCulture, $" This is about {name} itself, and not about a method that another class has in its place.");
        return said.ToString();
    }

    /// <summary>What the first method takes, in the order of C#, and with what the model leaves out because nothing reads it.</summary>
    private IEnumerable<string> InOrder(Func<ClaimInput, int, string> input, Func<(CodeParameter Code, bool IsRead, bool IsWritten), string> other)
    {
        int next = 0;
        foreach ((CodeParameter Code, bool IsRead, bool IsWritten) taken in Taken(First))
            yield return taken.IsRead ? input(Inputs[next], next++) : other(taken);
    }

    /// <summary>What stands in the brackets of a call of the first method.</summary>
    private string CallOf(Func<ClaimInput, int, string> input, Func<CodeParameter, string> unread)
        => IsCondition ? $"({string.Join(", ", Inputs.Select(input))})" : $"({string.Join(", ", InOrder(input, p => !p.IsWritten ? unread(p.Code) : $"{(p.Code.IsOnlyWritten ? "out" : "ref")} {p.Code.Name}"))})";

    /// <summary>What a round asks about what it leaves, as C#.</summary>
    private string RulesInWords() => string.Join(" && ", Test!.Steps!.Rules.Select(static r => ConditionText.Of(r)).OfType<string>());

    private static string Name(MethodModel model) => $"{model.Method.TypeName[(model.Method.TypeName.LastIndexOf('.') + 1)..]}.{model.Method.Name}";

    /// <summary>The calls that a test makes for these values, before and in its rounds.</summary>
    private List<string> CallsIn(object[] values)
    {
        var calls = new List<string>();
        _runner.Called = (call, given) => calls.Add(ConditionText.Call(call, [.. given.Select((v, i) => call.Parameters[i].IsThis ? CodeTypes.OfThis(call) == Test!.Steps!.Round.Parameters[0].Type ? Test.Steps.Round.Parameters[0].Name ?? "" : "" : call.Parameters[i].IsTested ? CodeText.OfObject(v, call.Parameters[i].Type) : CodeText.Of(v, call.Parameters[i].Type))])!);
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
            string before = string.Concat(Shown.Where(x => !IsRounds(x.Input)).Select(x => $"{x.Input.Name} = {x.Input.Show(values[x.Number])}, "));
            return $"{before}{NameOf(First)} {wrong}, after these calls: {string.Join("; ", CallsIn(values))}";
        }
        return IsCondition
            ? $"{string.Join(", ", Shown.Select(x => $"{x.Input.Name} = {x.Input.Show(values[x.Number])}"))}: the condition in {NameOf(First)} {wrong}"
            : $"{Name(First)}{CallOf((input, i) => input.Show(values[i]), static _ => "default")} {wrong}";
    }
}
