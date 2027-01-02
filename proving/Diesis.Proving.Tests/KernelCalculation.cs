// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using Diesis.Kernel;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The kernel calculates what a model gives, and the result is compared with that of .NET. Every comparison is a theorem <c>model = result</c> with the proof <c>rfl</c>,
/// which is right exactly when the kernel comes to the same value. The models and the theorems are one question to a session that holds the Lean library for models, and so
/// they are checked like any file.
/// </summary>
internal sealed class KernelCalculation
{
    private const string Loop = "Dotnet.loop", LoopEvaluated = "Dotnet.loop.evaluated", Recursion = "Dotnet.recursion", RecursionEvaluated = "Dotnet.recursion.evaluated";

    // The library is checked once for all tests.
    private static readonly Lazy<ProofSession> Library = new(static () =>
    {
        string path = Path.GetTempFileName();
        try
        {
            using (var packed = new GZipStream(File.OpenRead(CompiledCodeSupport.LibraryExport), CompressionMode.Decompress))
            using (FileStream plain = File.Create(path)) packed.CopyTo(plain);
            ProofSession session = ProofSession.Open(path);
            Assert.True(session.Base.Verdict == CheckVerdict.Accepted, $"{CompiledCodeSupport.LibraryExport}: {session.Base.Reason}");
            return session;
        }
        finally
        {
            File.Delete(path);
        }
    });

    private readonly IReadOnlyCollection<LeanStructure> _structures;
    private readonly IReadOnlyCollection<LeanDefinition> _models;
    private readonly int? _rounds;
    private readonly List<(Term Type, Term Model, Term Result, string About)> _comparisons = [];
    private readonly Dictionary<LeanBinder, Term> _variables = [];

    /// <param name="structures">The structures that the models use.</param>
    /// <param name="models">The models, each after those that it uses.</param>
    /// <param name="rounds">
    /// At most so many rounds of a loop are calculated. The library proves that this is the loop itself whenever the loop ends within them (<c>Dotnet.loop_of_rounds</c>). A loop that
    /// needs more ends as <c>unfinished</c>, which no compiled method gives. A method that calls itself has the calls inside each other in place of the rounds (<c>Dotnet.recursion_of_calls</c>).
    /// Null when no model has a loop.
    /// </param>
    public KernelCalculation(IReadOnlyCollection<LeanStructure>? structures = null, IReadOnlyCollection<LeanDefinition>? models = null, int? rounds = null)
        => (_structures, _models, _rounds) = (structures ?? [], models ?? [], rounds);

    /// <summary>Compares what a model gives with a result, when <see cref="Wrong"/> is asked.</summary>
    /// <param name="type">The type of both.</param>
    /// <param name="about">What is said when they are not the same.</param>
    public void Compare(LeanTerm type, LeanTerm model, LeanTerm result, string about) => _comparisons.Add((Of(type), Of(model), Of(result), about));

    /// <summary>What was said of the comparisons that do not hold, of the first ten of them. The kernel also checks everything that the models are made of.</summary>
    public IReadOnlyList<string> Wrong()
    {
        var wrong = new List<string>();
        while (wrong.Count < 10)
        {
            Question question = WithModels();
            for (int i = 0; i < _comparisons.Count; i++)
            {
                (Term type, Term model, Term result, _) = _comparisons[i];
                question.Theorem(NameOf(i), Equal(type, model, result), Same(type, result));
            }
            CheckResult answer = Library.Value.Check(question);
            if (answer.Verdict == CheckVerdict.Accepted) break;
            Assert.True(answer.Verdict == CheckVerdict.Rejected, answer.Reason);
            int first = _comparisons.Count - 1;
            while (first >= 0 && NameOf(first) != answer.FailedDeclaration) first--;
            Assert.True(first >= 0, $"{answer.FailedDeclaration}: {answer.Reason}");
            wrong.Add(_comparisons[first].About);
            _comparisons.RemoveAt(first);
        }
        return wrong;
    }

    /// <summary>Whether the kernel calculates the same value for two terms. That the question itself has a meaning is asked too.</summary>
    public bool IsSame(LeanTerm type, LeanTerm a, LeanTerm b) => IsSame(Of(type), a, b);

    /// <inheritdoc cref="IsSame(LeanTerm, LeanTerm, LeanTerm)"/>
    public bool IsSame(Term type, LeanTerm a, LeanTerm b)
    {
        Question question = WithModels();
        Term second = Of(b), asked = question.Definition("asked", Term.Prop, Equal(type, Of(a), second));
        question.Theorem("same", asked, Same(type, second));
        CheckResult answer = Library.Value.Check(question);
        if (answer.Verdict == CheckVerdict.Accepted) return true;
        Assert.True((answer.Verdict, answer.FailedDeclaration) == (CheckVerdict.Rejected, "same"), $"{answer.FailedDeclaration}: {answer.Reason}");
        return false;
    }

    private static string NameOf(int comparison) => "comparison" + comparison.ToString(CultureInfo.InvariantCulture);

    private static Term Equal(Term type, Term a, Term b) => Term.Constant("Eq", 1)[type, a, b];

    private static Term Same(Term type, Term a) => Term.Constant("Eq.refl", 1)[type, a];

    private Question WithModels()
    {
        var question = new Question();
        if (_rounds is { } rounds)
        {
            Term outcome = Term.Constant("Dotnet.Outcome"), step = Term.Constant("Dotnet.Step"), most = Of(LeanSyntax.Nat(rounds));
            question.Definition(LoopEvaluated, OfTwo(Term.Pi, (state, result) => Term.Arrow(Term.Arrow(state, outcome[step[state, result]]), Term.Arrow(state, outcome[result]))),
                OfTwo(Term.Lambda, (state, result) => Term.Constant("Dotnet.rounds")[state, result, most]));
            question.Definition(RecursionEvaluated, OfTwo(Term.Pi, (given, result) => Term.Arrow(Term.Arrow(Term.Arrow(given, outcome[result]), Term.Arrow(given, outcome[result])), Term.Arrow(given, outcome[result]))),
                OfTwo(Term.Lambda, (given, result) => Term.Constant("Dotnet.calls")[given, result, most]));
        }
        foreach (LeanStructure structure in _structures) question.Structure(structure.Name, [.. AllFields(structure)]);
        foreach (LeanDefinition model in _models) question.Definition(model.Name, Of(model.Type), Of(model.Value));
        return question;

        IEnumerable<(string, Term)> AllFields(LeanStructure structure)
        {
            foreach ((string name, LeanTerm type) in structure.Fields) yield return (name, Of(type));
        }
    }

    private static Term OfTwo(Func<string, Term, Func<Term, Term>, TermBinder, Term> binder, Func<Term, Term, Term> body)
        => binder("a", Term.Type, a => binder("b", Term.Type, b => body(a, b), TermBinder.Explicit), TermBinder.Explicit);

    private Term Of(LeanTerm term) => term switch
    {
        LeanNotation written => Of(written.Term),
        LeanChoice choice => Of(choice.Term),
        LeanRecord record => Of(record.Term),
        LeanConst constant => Term.Constant(Calculated(constant.Name), [.. Array.ConvertAll([.. constant.Levels], static level => (Universe)level)]),
        LeanNumber number => Term.Number(number.Value),
        LeanText text => Term.Text(text.Value),
        LeanVariable variable => _variables[variable.Binder],
        LeanApplication application => Of(application.Function)[Of(application.Argument)],
        LeanLambda { IsType: true } type => Term.Pi(type.Binder.Name, Of(type.Binder.Type), value => Under(type.Binder, value, type.Body)),
        LeanLambda lambda => Term.Lambda(lambda.Binder.Name, Of(lambda.Binder.Type), value => Under(lambda.Binder, value, lambda.Body)),
        LeanLet let => Term.Let(let.Binder.Name, Of(let.Binder.Type), Of(let.Value), value => Under(let.Binder, value, let.Body)),
        _ => throw new InvalidOperationException($"No term for {term.GetType().Name}."),
    };

    private string Calculated(string constant) => (_rounds, constant) switch
    {
        (not null, Loop) => LoopEvaluated,
        (not null, Recursion) => RecursionEvaluated,
        _ => constant,
    };

    // One binder object can stand in two terms, one after the other: in a definition's type and in its value.
    private Term Under(LeanBinder binder, Term value, LeanTerm body)
    {
        _variables.Add(binder, value);
        Term result = Of(body);
        _variables.Remove(binder);
        return result;
    }
}
