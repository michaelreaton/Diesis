// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Loops that a <c>goto</c> enters in the middle: what runs up to the next round is written once more in front of them.</summary>
public class JumpsTests
{
    private const string Samples = "Diesis.Samples.Jumps";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_model_gives_what_the_compiled_method_gives(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, Samples);
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(5);
        int runs = 0;
        var wrong = new List<string>();
        foreach ((MethodModel model, string _) in models.Methods.Where(static m => m.Model.Method.TypeName == Samples))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            IReadOnlyList<Type> leaves = CompiledCodeSupport.LeavesOf(model, compiled);
            foreach (object?[] drawn in CompiledCodeSupport.Inputs(leaves, random, 400))
            {
                // A way is chosen by a small number.
                object?[] input = [.. drawn];
                if (compiled.GetParameters()[^1].Name == "way" && random.Next(4) > 0) input[^1] = random.Next(4);
                runs++;
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs >= 2800, $"only {runs} runs");
    }

    [Fact]
    public void An_exception_from_one_part_of_the_loop_to_another_is_refused()
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal("a jump into the middle of a loop",
                Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedJumps.CaughtOnBothWays")).Construct);
    }

    /// <summary>Drawn code with jumps from anywhere to anywhere. With the same answers to its questions it does the same steps in the same order, before and after.</summary>
    [Fact]
    public void The_same_instructions_run_in_the_same_order()
    {
        var random = new Random(1);
        int entered = 0;
        for (int n = 0; n < 8000; n++)
        {
            List<CilInstruction> code = Draw(random, random.Next(3, 14)), changed = [.. code];
            var copiedFrom = new Dictionary<int, int>();
            bool isEntered = BlocksOf(code).JumpIntoLoop is not null;
            Assert.True(new LoopEntries(changed, copiedFrom, static _ => []).MakeSingle());
            Assert.Null(BlocksOf(changed).JumpIntoLoop);
            // Usual code stays as it is.
            Assert.Equal(!isEntered, changed.SequenceEqual(code));
            if (!isEntered) continue;
            entered++;
            for (int run = 0; run < 8; run++)
            {
                int seed = random.Next();
                Assert.Equal(Steps(code, [], seed), Steps(changed, copiedFrom, seed));
            }
        }
        Assert.True(entered > 1000, $"only {entered} times a jump into a loop");

        static CodeBlocks BlocksOf(List<CilInstruction> code) => new(code, 0, 0, 0, "drawn");
    }

    /// <summary>Each instruction is two long, so that an offset is no index.</summary>
    private static List<CilInstruction> Draw(Random random, int count)
    {
        var code = new List<CilInstruction>();
        for (int i = 0; i < count; i++)
        {
            int target = 2 * random.Next(count);
            (ILOpCode operation, long operand, int[] targets) = random.Next(i == count - 1 ? 3 : 10) switch
            {
                0 => (ILOpCode.Ret, 0L, (int[])[]),
                1 or 2 => (ILOpCode.Br, target, []),
                3 or 4 or 5 or 6 => (ILOpCode.Brtrue, target, []),
                7 => (ILOpCode.Switch, 0, [target, 2 * random.Next(count), 2 * random.Next(count)]),
                _ => (ILOpCode.Nop, 0, []),
            };
            code.Add(new CilInstruction(2 * i, 2 * i + 2, operation, operand, targets));
        }
        return code;
    }

    /// <summary>What runs, by the places in the code as it was, for drawn answers to each question. A jump that was added is none of them.</summary>
    private static List<int> Steps(List<CilInstruction> code, Dictionary<int, int> copiedFrom, int seed)
    {
        var answers = new Random(seed);
        var at = code.ToDictionary(static i => i.Offset);
        var steps = new List<int>();
        CilInstruction now = code[0];
        Dictionary<int, ILOpCode> before = code.Where(i => !copiedFrom.ContainsKey(i.Offset)).ToDictionary(static i => i.Offset, static i => i.Operation);
        while (steps.Count < 200)
        {
            int origin = copiedFrom.GetValueOrDefault(now.Offset, now.Offset);
            bool isAdded = now.Operation == ILOpCode.Br && before[origin] != ILOpCode.Br;
            if (!isAdded) steps.Add(origin);
            if (now.Operation == ILOpCode.Ret) break;
            int next = now.Operation switch
            {
                ILOpCode.Br => (int)now.Operand,
                ILOpCode.Brtrue when answers.Next(2) == 0 => (int)now.Operand,
                ILOpCode.Switch when answers.Next(4) is var way && way < 3 => now.Targets[way],
                _ => now.Next,
            };
            now = at[next];
        }
        return steps;
    }
}
