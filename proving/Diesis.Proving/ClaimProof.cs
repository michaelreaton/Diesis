// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.Proving;

/// <summary>One way to prove a claim: the tactics, how they are called in a message, theorems of their own that they need, and whether they need <see cref="CodeModels.WalkModule"/>.</summary>
internal sealed record ProofWay(string Name, string Tactics, string Before = "", bool IsWalk = false);

/// <summary>
/// Tries to prove a claim without a person: several ways side by side, each in a file of its own, and the first that Lean accepts is taken. That Lean accepts it is only the
/// reason to write it down. Whether it is a proof, the kernels say later about the exported file.
/// </summary>
internal sealed partial class ClaimProof(MethodClaim claim, ProofFolder folder, Task<bool>? walk = null)
{
    /// <summary>How many ways are tried at the same time.</summary>
    private static int AtOnce => Math.Clamp(Environment.ProcessorCount / 2, 1, 6);

    /// <summary>For the ways through loops and the walk: the time given by the caller is the limit, also for what Lean does with a long proof after its last tactic.</summary>
    private const string Unlimited = "set_option maxHeartbeats 0\n";

    /// <summary>The proof as a file for the folder, or null when none was found within the time.</summary>
    public string? Find(TimeSpan most)
    {
        string work = folder.In(Path.Combine(".lake", "diesis", "tries"));
        Directory.CreateDirectory(work);
        using var stop = new CancellationTokenSource();
        using var time = CancellationTokenSource.CreateLinkedTokenSource(stop.Token);
        time.CancelAfter(most);
        // The time of the walk begins when Lean has read its module.
        using var walkTime = CancellationTokenSource.CreateLinkedTokenSource(stop.Token);
        using var places = new SemaphoreSlim(AtOnce);
        ProofWay? found = FirstOf(Ways().Where(way => !way.IsWalk || walk is not null).Select((way, number) => Task.Run(async () =>
        {
            CancellationToken end = way.IsWalk ? walkTime.Token : time.Token;
            try
            {
                if (way.IsWalk)
                {
                    if (!await walk!.WaitAsync(end).ConfigureAwait(false)) return null;
                    walkTime.CancelAfter(most);
                }
                await places.WaitAsync(end).ConfigureAwait(false);
            }
            catch (OperationCanceledException)
            {
                return null;
            }
            try
            {
                string file = Path.Combine(work, $"{claim.Theorem}_{number}.lean");
                File.WriteAllText(file, Text(way) + $"#print axioms {claim.Theorem}\n");
                if (!Accepted(file, end)) return null;
                return way;
            }
            finally
            {
                places.Release();
            }
        })), stop);
        if (found is not null) return Text(found);
        IsTimeOver = time.IsCancellationRequested || walkTime.IsCancellationRequested;
        return null;
    }

    /// <summary>What the first try gives that gives anything, or null when all of them have ended without. No other one runs any more then, also when one has failed: all of them read a library that the caller closes.</summary>
    /// <param name="tries">Gives the tries, and each is running then.</param>
    /// <param name="stop">Stops the others.</param>
    internal static T? FirstOf<T>(IEnumerable<Task<T?>> tries, CancellationTokenSource stop) where T : class
    {
        List<Task<T?>> open = [];
        try
        {
            foreach (Task<T?> one in tries) open.Add(one);
            while (open.Count > 0)
            {
                Task<T?> done = Task.WhenAny(open).GetAwaiter().GetResult();
                open.Remove(done);
                if (done.GetAwaiter().GetResult() is { } found) return found;
            }
            return null;
        }
        finally
        {
            if (open.Count > 0) StopAndWait(stop, Task.WhenAll(open));
        }
    }

    /// <summary>Stops what runs beside the work, and comes back when it has ended. What it says then, and whether it failed, does not matter any more: the work has its answer, or its own fault.</summary>
    internal static void StopAndWait(CancellationTokenSource stop, Task running)
    {
        try
        {
            stop.Cancel();
        }
        finally
        {
            running.ConfigureAwait(ConfigureAwaitOptions.SuppressThrowing).GetAwaiter().GetResult();
        }
    }

    /// <summary>Whether the search ended because of its time, and not because each way gave up.</summary>
    private bool IsTimeOver { get; set; }

    private bool Accepted(string file, CancellationToken stop)
    {
        var lines = new List<string>();
        int? exit = ProveCommand.Lean(folder, ["env", "lean", Path.GetFullPath(file)], lines.Add, stop);
        string all = string.Join('\n', lines);
        if (exit != 0 || stop.IsCancellationRequested) return false;
        return Axioms().Match(all) is { Success: true } rests
            ? rests.Groups[1].Value.Split([',', ' ', '\n'], StringSplitOptions.RemoveEmptyEntries).All(static a => a is "propext" or "Quot.sound" or "Classical.choice")
            : all.Contains("does not depend on any axioms", StringComparison.Ordinal);
    }

    private string Text(ProofWay way) => Text(way.Tactics, way.Before, way.IsWalk ? CodeModels.WalkModule : CodeModels.LibraryModule + "Bits");

    /// <summary>The theorem with this proof, as a file.</summary>
    public string Text(string proof, string before = "", string library = CodeModels.LibraryModule + "Bits")
    {
        (string given, string says) = claim.InLean();
        return $"""
            import Compiled
            import {library}
            open Dotnet

            {before}set_option linter.unusedSimpArgs false
            set_option maxRecDepth 4000 in
            /-- {claim.InWords().Replace("-/", "- /", StringComparison.Ordinal)} -/
            theorem {claim.Theorem}{given} :
                {says} := by
              {proof.Replace("\n", "\n  ", StringComparison.Ordinal)}

            """.ReplaceLineEndings("\n");
    }

    private IEnumerable<ProofWay> Ways()
    {
        if (claim.Kind == ClaimKind.Rounds) return RoundWays();
        if (claim.Kind == ClaimKind.FirstPart) return [new ProofWay("both runs side by side", "side_by_side", Unlimited)];
        if (claim.Models.Definitions.Any(static d => d.Name.EndsWith(LeanNames.OneCall, StringComparison.Ordinal))) return WaysOfItself();
        return EveryCase() is { } cases ? PlainWays().Prepend(cases) : PlainWays();
    }

    /// <summary>
    /// For methods that call themselves. Two of them, or one and a loop, do the same when one call does what one call or one round of the other does. That is so where the call is
    /// the last thing that a method does. Whatever else is claimed needs a rule that a person gives.
    /// </summary>
    private IEnumerable<ProofWay> WaysOfItself()
    {
        if (claim.Kind != ClaimKind.Same) yield break;
        string[] names = [.. claim.Models.Definitions.Select(static d => d.Name)];
        string whole = string.Join(", ", names.Where(n => !names.Any(m => LeanNames.IsPartOf(n, m)))), parts = string.Join(", ", names.Where(n => names.Any(m => LeanNames.IsPartOf(n, m))));
        (bool one, bool two) = (CallsItself(claim.First), CallsItself(claim.Second!));
        if (one && two) yield return new ProofWay("one call of each", Tactics("", "recursion_same ?_ _", "self s", ""));
        if (one != two && Start(two ? claim.First : claim.Second!) is { } start)
            yield return new ProofWay("one call and one round", Tactics(two ? "symm\n" : "", $"recursion_as_loop ({start}) ?_ _", "self next same s", "same, "));

        bool CallsItself(MethodModel model) => names.Contains(LeanNames.Of(model.Method) + LeanNames.OneCall);

        string Tactics(string turned, string rule, string given, string known) => $"""
            simp only [{whole}, Outcome.value_bind, Outcome.throws_bind]
            {turned}refine {rule}
            intro {given}
            simp only [{parts}, {known}Outcome.value_bind, Outcome.throws_bind, Outcome.bind_ite] <;> (repeat' split) <;> simp_all
            """.ReplaceLineEndings("\n");

        // What the loop of a method has in its variables at the beginning, as a function of all parameters together.
        static string? Start(MethodModel model)
        {
            if (model.Root.Step is not LoopStep { State.Count: > 0 } loop) return null;
            IReadOnlyList<ModelValue> all = model.Parameters;
            LeanTerm[] types = [.. all.Select(static p => LeanSyntax.TypeOf(p.Type))];
            (ModelValue, LeanBinder)[] around = [.. all.Select((p, i) => (p, new LeanBinder(
                "s" + string.Concat(Enumerable.Repeat(".2", i)) + (i < all.Count - 1 ? ".1" : ""), types[i])))];
            string[] values = [.. loop.State.Select(v => ModelWriter.Function(around, [], v.Value).Write(200))];
            return $"fun (s : {LeanSyntax.TypeOfAll(types).Write()}) => {(values.Length == 1 ? values[0] : $"({string.Join(", ", values)})")}";
        }
    }

    /// <summary>The claim for each number, when there is one and it has few values.</summary>
    private ProofWay? EveryCase()
    {
        if (claim.Kind != ClaimKind.Holds || claim.Inputs is not [{ Type.IsBits: true } only]) return null;
        BigInteger least = only.IsSigned ? -(BigInteger.One << (only.Type.Width - 1)) : 0, most = least + (BigInteger.One << only.Type.Width) - 1;
        foreach (ClaimLimit limit in claim.Limits)
        {
            if (limit.Range is not { } range) continue;
            if (range.Least is { } low) least = BigInteger.Max(least, low);
            if (range.Most is { } high) most = BigInteger.Min(most, high);
        }
        BigInteger count = most - least + 1;
        if (count <= 0 || count > MostCases) return null;
        int power = 0;
        while (1 << power < count) power++;
        string x = only.Name;
        return new ProofWay("case by case", only.IsSigned
            ? $"have least := BitVec.le_toInt {x}\nhave most := BitVec.toInt_lt (x := {x})\nsimp only [Nat.reduceSub, Nat.reducePow, Int.reducePow, Int.reduceNeg] at least most\nlook_at_every {x} ({least}) {count} {power} with every_case"
            : $"have range := {x}.isLt\nlook_at_every {x} {least} {count} {power} with every_case_unsigned");
    }

    /// <summary>The kernel looks at that many cases in some seconds.</summary>
    private const int MostCases = 1 << 15;

    /// <summary>A rule that holds before every round, and that each round keeps.</summary>
    private IEnumerable<ProofWay> RoundWays()
    {
        string[] names = [.. claim.Models.Definitions.Select(static d => d.Name).Where(static n => !n.Contains(".loop", StringComparison.Ordinal))];
        if (Walks() is not var (walks, before)) yield break;
        if ((Rule ??= new RoundRule(claim).Find()) is not { } rule) yield break;
        LeanDefinition text = ModelWriter.Write(rule)[0];
        OldTestSteps steps = claim.Test!.Steps!;
        string state = steps.Definition.Parameters[0].Name.TrimStart('_'), rounds = claim.Inputs[^1].Name;
        string used = string.Concat(names.Concat(walks).Select(static n => n + ", "));
        var stateBinder = new LeanBinder(state, LeanSyntax.TypeOf(claim.First.Result));
        string[] lists = [.. ListsIn(steps.Values, steps.Round.Parameters[0]).Select(v => ModelWriter.Function([(steps.Round.Parameters[0], stateBinder)], [], v).Write(200))];
        if (lists.Length == 0)
        {
            if (walks.Count > 0) yield break;
            string unfolded = $"try simp only [{used}Outcome.value_bind, Outcome.throws_bind, Outcome.bind_ite, Outcome.value.injEq]";
            foreach ((string name, string tactic) in ((string, string)[])[("bit by bit", "by_its_bits"), ("as plain numbers", "by_its_numbers")])
                yield return new ProofWay($"a rule for each round, {name}", $"""
                    -- What is true before every round.
                    refine rounds_return _ _ (fun{text.WriteParameters()} => {text.Body.Write(4)}) ?_ ?_ {rounds}
                    · {unfolded}
                      {tactic}
                    · intro {state} x before
                      simp only [Outcome.value.injEq] at before
                      {unfolded}
                      {tactic}
                    """.ReplaceLineEndings("\n"));
            yield break;
        }
        // With a list that grows: how long it can be, and what loops over it make of one more element.
        string sizes = string.Join(" ∧ ", lists.Select(static l => l + ".size ≤ n")), small = string.Concat(lists.Select((l, i) => $"\n  have small{i} : {l}.size < 2147483648 := by omega"));
        yield return new ProofWay("a rule for each round, with lists that grow", $"""
            -- What is true before every round, when there were n of them.
            refine rounds_return_sized _ _ (fun n{text.WriteParameters().Replace("(_", "(", StringComparison.Ordinal)} => ({sizes}) ∧
              ({text.Body.Write(6)} : Outcome Bool) = .value true) ?_ ?_ {rounds} (by assumption)
            · grown [{used.TrimEnd(' ', ',')}] [Outcome.value_bind]
              all_goals grown_rest
            · intro n {state} x few before
              obtain ⟨size, before⟩ := before{small}
              grown [{used.TrimEnd(' ', ',')}] at before
              grown [{used.TrimEnd(' ', ',')}] [before]
              all_goals grown_rest
            """.ReplaceLineEndings("\n"), before);
    }

    private static IEnumerable<ModelValue> ListsIn(ModelValues values, ModelValue value)
        => value.Type.Kind == ModelTypeKind.Array ? [value] : Enumerable.Range(0, value.Type.Parts.Count).SelectMany(i => ListsIn(values, values.Part(value, i)));

    /// <summary>What was guessed to be true before every round of an old test.</summary>
    private MethodModel? Rule { get; set; }

    private IEnumerable<ProofWay> PlainWays()
    {
        string[] names = [.. claim.Models.Definitions.Select(static d => d.Name).Where(n => !claim.IsWrittenOut || n != LeanNames.Of(claim.First.Method))];
        if (names.Any(static n => n.Contains(".loop", StringComparison.Ordinal)))
        {
            foreach (ProofWay way in WalkWays(names)) yield return way;
            yield return Walk;
            yield break;
        }
        string unfolded = names.Length == 0 ? "" : $"simp only [{string.Join(", ", names)}, Outcome.value_bind, Outcome.throws_bind]\n";
        // Two methods can be the same step by step, such as a question before a division and a catch behind it; a claim whose model already reduced to true closes on unfolding alone.
        if (claim.Kind == ClaimKind.Same || (unfolded.Length > 0 && claim.First.Root.Step is ReturnStep { Result.Operation: ModelOperation.True }))
            yield return new ProofWay("step by step", unfolded.TrimEnd('\n'));
        if (UsesDecimal) yield return new ProofWay("by the rules of rounding", unfolded + "by_rounding");
        if (UsesDateTime)
        {
            string kept = names.Length == 0 ? "" : $"simp (config := {{ zeta := false }}) only [{string.Join(", ", names)}, Outcome.value_bind, Outcome.throws_bind]\n";
            yield return new ProofWay("step by step, as plain numbers", kept + "by_its_steps");
        }
        if (IgnoresCase)
        {
            yield return new ProofWay("one character after the other, in either case", unfolded + "by_its_characters");
            yield return new ProofWay("one character after the other, in either case, as it runs", unfolded + "in_any_case\nby_its_walk", Unlimited, IsWalk: true);
        }
        if (claim.HasTexts) yield return new ProofWay("one question about a text after the other", unfolded + "by_its_texts");
        if (HasNewOrder) yield return new ProofWay("with what is known of a sorted array", unfolded + "by_its_order");
        yield return new ProofWay("bit by bit", unfolded + "by_its_bits");
        yield return new ProofWay("as plain numbers", unfolded + "by_its_numbers");
        if (claim.Kind == ClaimKind.Same && (HasArray(claim.First.Result) || ReadsArray)) yield return new ProofWay("one place of an array after the other", unfolded + "by_its_places");
        yield return new ProofWay("as plain numbers, with masks and quotients", unfolded + "by_its_quotients");
        yield return new ProofWay("as remainders", unfolded + "by_its_rests");
        yield return Walk;
    }

    /// <summary>In the order in which the method runs, with a name and limits for every number. A loop is followed when it is known how many rounds it makes, and proved by induction otherwise.</summary>
    private static ProofWay Walk { get; } = new("step by step as it runs", "by_its_walk", Unlimited, IsWalk: true);

    /// <summary>Two methods are followed round by round. And when every loop goes through an array and builds something up, a claim about two of them is one about one step of each.</summary>
    private IEnumerable<ProofWay> WalkWays(string[] names)
    {
        if (claim.Kind == ClaimKind.Same) yield return new ProofWay("both methods round by round", "round_by_round", Unlimited);
        if (Walks() is not var (walks, before)) yield break;
        string unfold = $"simp only [{string.Join(", ", names.Where(static n => !n.Contains(".loop", StringComparison.Ordinal)))}, Outcome.value_bind, Outcome.throws_bind]", folds = $"as_folds [{string.Join(", ", walks)}]";
        const string Ends = "steps_agree";
        yield return new ProofWay("one step of each loop", $"{unfold}\n{folds}\nall_goals {Ends}", before);
        if (claim.Inputs.Where(static i => i.Type.Kind == ModelTypeKind.Array).ToList() is [var only])
            yield return new ProofWay("one step of each loop after the first element", $"{unfold}\nobtain ⟨elements⟩ := {only.Name}\ncases elements <;> {folds} <;> {Ends}", before);
    }

    /// <summary>A theorem for each loop, by name, and all of them as text. Null when one of the loops is of another kind.</summary>
    private (List<string> Names, string Text)? Walks()
    {
        var names = new List<string>();
        var text = new StringBuilder();
        foreach ((MethodModel model, _) in claim.Models.Methods.Where(static m => LoopsIn(m.Model.Root).Any()))
        {
            string name = $"{claim.Theorem}_loop{names.Count + 1}";
            if (ArrayWalk.Theorem(model, name) is not { } theorem) return null;
            names.Add(name);
            text.Append(theorem);
        }
        return (names, text.ToString());
    }

    /// <summary>What is left for a person or an agent, in words of the program. For the file that they go on with.</summary>
    public string Left()
    {
        var text = new StringBuilder();
        (LoopStep Loop, MethodModel Of)[] loops = [.. claim.Models.Methods.SelectMany(static m => LoopsIn(m.Model.Root).Select(l => (l, m.Model)))];
        if (claim.Kind == ClaimKind.Rounds)
        {
            text.Append(Rule is { } rule ? $"The rule that was tried for the time before each round: {ConditionText.Of(rule) ?? "true"}. What is left: show that a round keeps it, or say a better one (`rounds_return`)."
                : "What is left: say what is true before each round, so that no round can fail, and show that every round keeps it so (`rounds_return`).");
        }
        else if (claim.Models.Definitions.Where(static d => d.Name.EndsWith(LeanNames.OneCall, StringComparison.Ordinal)).ToList() is { Count: > 0 } itself)
        {
            text.Append("A method calls itself: ").Append(string.Join(", ", itself.Select(static d => d.Name[(LeanNames.Models.Length + 1)..^LeanNames.OneCall.Length]))).Append(".\n")
                .Append("What is left: say what holds of a call, and show that it does when it holds of the calls in it (`recursion_returns`, with a number that gets smaller). A call that is the last thing a method does is a round of a loop (`recursion_as_loop`).");
        }
        else if (loops.Length > 0)
        {
            text.Append("It has loops: ").Append(string.Join(", ", loops.GroupBy(static l => l.Of).Select(static g => $"{g.Count()} in {g.Key.Method.TypeName}.{g.Key.Method.Name}"))).Append(".\n")
                .Append(claim.Kind switch
                {
                    ClaimKind.Same => "What is left: say how the variables of the two loops belong together before each round, and show that one more round keeps that so (`loop_same`). `round_by_round !` shows how far it comes by itself.",
                    ClaimKind.FirstPart => "What is left: say how the variables of the two runs belong together before each round, and show that this stays so until the shorter input ends (`loop_beside`, `loop_and_longer`). `side_by_side !` shows how far it comes by itself.",
                    _ => "What is left: say what is true of the variables before each round, and show that one more round keeps it so (`loop_returns`, `loop_over_array`).",
                });
        }
        else
        {
            string[] products = [.. claim.Models.Methods.Where(static m => ValuesIn(m.Model.Root).Any(IsProduct)).Select(static m => $"{m.Model.Method.TypeName}.{m.Model.Method.Name}")];
            text.Append(products.Length > 0
                ? $"{string.Join(" and ", products)} {(products.Length == 1 ? "multiplies or divides" : "multiply or divide")} two numbers that are both unknown. What is left: how large the result can get, as a fact of its own before the last step (`Int.mul_le_mul`, `Int.ediv_le_of_le_mul`)."
                : UsesBitsOfBigIntegers ? "It asks for the bits of a BigInteger, which has no number of bits that all could be tried. What is left: the theorems about them (`BigInteger.and_returns`, `BigInteger.or_returns`, `BigInteger.xor_returns`, `BigInteger.pow_returns`) say what each result is, for numbers with a limit."
                : IsTimeOver ? "It has no loop, and still neither its bits nor its numbers gave an answer in the time. What is left: split it, for example into one claim for each branch, or give it more time with --seconds."
                : "It has no loop, and still every way that is tried here gave up before the time was over, so more time does not help. What is left: split it, for example into one claim for each branch.");
        }
        return text.ToString();
    }

    private static bool HasArray(ModelType type) => type.Kind == ModelTypeKind.Array || type.Parts.Any(static p => HasArray(p.Type));

    private bool ReadsArray => claim.Models.Methods.Any(static m => ValuesIn(m.Model.Root).Any(static v => v.Operation == ModelOperation.Element));

    /// <summary>Whether an array is sorted or turned round.</summary>
    private bool HasNewOrder => claim.Models.Methods.Any(static m => ValuesIn(m.Model.Root).Any(static v => v.Operation is ModelOperation.Sort or ModelOperation.Reverse));

    private bool UsesDecimal => claim.Models.Methods.Any(static m => PlacesIn(m.Model.Root).Any(static p => p.Step is CallStep { Function: { } function } && function.Arguments.Contains(ModelType.Decimal))
        || ValuesIn(m.Model.Root).Any(static v => v.Operation == ModelOperation.Calculate && v.Arguments.Any(static a => a.Type == ModelType.Decimal)));

    private bool IgnoresCase => claim.Models.Methods.Any(static m => ValuesIn(m.Model.Root)
        .Any(static v => v.Operation == ModelOperation.Calculate && RealFunction.All[(int)v.Literal] is var asked && (asked == RealFunction.SameIgnoringCase || asked == RealFunction.CompareIgnoringCase)));

    private bool UsesDateTime => claim.Models.Methods.Any(static m => m.Model.Method.TypeName == "System.DateTime"
        || m.Model.Parameters.Any(static p => p.Type.Name == "System.DateTime")
        || ValuesIn(m.Model.Root).Any(static v => v.Type.Name == "System.DateTime"));

    /// <summary>What is known of a <c>BigInteger</c> by theorems and not by trying its bits.</summary>
    private bool UsesBitsOfBigIntegers => claim.Models.Methods.Any(static m => PlacesIn(m.Model.Root).Any(static p => p.Step is CallStep { Function: { } function } && function.Arguments.Contains(ModelType.BigInteger)
        && function.Name[(function.Name.LastIndexOf('.') + 1)..] is "and" or "or" or "xor" or "not" or "shl" or "shr" or "pow" or "modPow"));

    private static bool IsProduct(ModelValue value) => value.Operation is ModelOperation.Multiply or ModelOperation.SignedDivide or ModelOperation.UnsignedDivide or ModelOperation.SignedRemainder or ModelOperation.UnsignedRemainder
        && value.Arguments.Count(static a => !a.IsLiteral) == 2;

    private static IEnumerable<StepPlace> PlacesIn(StepPlace root)
    {
        var open = new Stack<StepPlace>([root]);
        while (open.TryPop(out StepPlace? place))
        {
            yield return place;
            if (place.Step is LoopStep loop) open.Push(loop.Round);
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
    }

    private static HashSet<ModelValue> ValuesIn(StepPlace root)
    {
        var found = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>(PlacesIn(root).SelectMany(static p => p.Step.Values));
        while (open.TryPop(out ModelValue? value))
            if (found.Add(value))
                foreach (ModelValue part in value.Arguments) open.Push(part);
        return found;
    }

    private static IEnumerable<LoopStep> LoopsIn(StepPlace root) => PlacesIn(root).Select(static p => p.Step).OfType<LoopStep>();

    [GeneratedRegex(@"depends on axioms: \[([^\]]*)\]")]
    private static partial Regex Axioms();
}
