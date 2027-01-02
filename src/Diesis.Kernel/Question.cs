// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Runtime.CompilerServices;
using System.Text;
using System.Text.Json;
using Diesis.Cli;

namespace Diesis.Kernel;

/// <summary>
/// Declarations built in C#, to be checked on top of the library of a <see cref="ProofSession"/>. Each
/// may use those before it.
/// </summary>
/// <remarks>
/// A question is written as an export and read like any other, so it takes no way of its own
/// into the kernel. Of the inductive types it can have <see cref="Structure"/>. All others have to come from Lean.
/// </remarks>
public sealed class Question
{
    private static readonly string[] Styles = ["default", "implicit", "strictImplicit", "instImplicit"];

    private readonly StringBuilder _lines = new();
    private readonly Dictionary<string, int> _names = new(StringComparer.Ordinal);
    private readonly NameTable _known = new();
    private readonly Dictionary<int, int> _nameLines = new() { [NameId.Anonymous.Value] = 0 };
    private readonly Dictionary<string, int> _levels = new(StringComparer.Ordinal), _terms = new(StringComparer.Ordinal);

    // A term that does not use a variable from outside is written once, wherever it occurs.
    private readonly Dictionary<Term, int> _closed = new(ReferenceEqualityComparer.Instance);

    /// <summary>Makes a question that declares nothing yet.</summary>
    public Question()
    {
        _lines.Append("{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":").Append(Quoted(LeanProfile.ExportVersion))
            .Append("},\"format\":{\"version\":").Append(Quoted(LeanProfile.ExportVersion))
            .Append("},\"lean\":{\"githash\":").Append(Quoted(LeanProfile.GitHash))
            .Append(",\"version\":").Append(Quoted(LeanProfile.Version)).Append("}}}\n");
    }

    /// <summary>Adds a theorem.</summary>
    /// <param name="name">Its name, which the library must not have.</param>
    /// <param name="statement">What it states.</param>
    /// <param name="proof">Its proof, a term of that type.</param>
    /// <param name="universes">The names of its universe parameters.</param>
    /// <returns>The theorem as a term for what follows, when it has no universe parameters.</returns>
    public Term Theorem(string name, Term statement, Term proof, params string[] universes)
    {
        int n = Declared(name, universes, out string parameters);
        int type = Closed(statement, nameof(statement)), value = Closed(proof, nameof(proof));
        Line($"{{\"thm\":{{\"all\":[{n}],\"levelParams\":[{parameters}],\"name\":{n},\"type\":{type},\"value\":{value}}}}}");
        return Term.Constant(name);
    }

    /// <summary>Adds a definition, which the kernel may unfold.</summary>
    /// <param name="name">Its name, which the library must not have.</param>
    /// <param name="type">Its type.</param>
    /// <param name="value">Its value.</param>
    /// <param name="universes">The names of its universe parameters.</param>
    /// <returns>The definition as a term for what follows, when it has no universe parameters.</returns>
    public Term Definition(string name, Term type, Term value, params string[] universes)
    {
        int n = Declared(name, universes, out string parameters);
        int t = Closed(type, nameof(type)), v = Closed(value, nameof(value));
        Line($"{{\"def\":{{\"all\":[{n}],\"hints\":\"abbrev\",\"levelParams\":[{parameters}],\"name\":{n},\"safety\":\"safe\",\"type\":{t},\"value\":{v}}}}}");
        return Term.Constant(name);
    }

    /// <summary>Adds an axiom. What rests on it is not proved, and <see cref="DeclarationInfo.IsProved"/> says so.</summary>
    /// <param name="name">Its name, which the library must not have.</param>
    /// <param name="statement">What it states.</param>
    /// <param name="universes">The names of its universe parameters.</param>
    /// <returns>The axiom as a term for what follows, when it has no universe parameters.</returns>
    public Term Axiom(string name, Term statement, params string[] universes)
    {
        int n = Declared(name, universes, out string parameters);
        int type = Closed(statement, nameof(statement));
        Line($"{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[{parameters}],\"name\":{n},\"type\":{type}}}}}");
        return Term.Constant(name);
    }

    /// <summary>
    /// Adds a structure without parameters: a type with one constructor, <c>name.mk</c>, which takes the fields, and for each field a function <c>name.field</c> that reads it.
    /// </summary>
    /// <param name="name">Its name, which the library must not have.</param>
    /// <param name="fields">The name and the type of each field. A type can use neither another field nor the structure itself.</param>
    /// <returns>The structure as a term for what follows.</returns>
    /// <exception cref="ArgumentException">A name is not one of Lean, or the type of a field names the structure. The question then declares nothing more than before.</exception>
    public Term Structure(string name, params (string Name, Term Type)[] fields)
    {
        ArgumentNullException.ThrowIfNull(fields);
        int n = Declared(name, [], out _), maker = Name(name + ".mk"), recursor = Name(name + ".rec"), level = Name("u");
        Term self = Term.Constant(name), made = Term.Constant(name + ".mk");
        Term Motive(Func<Term, Term> body, bool asType)
        {
            Term type = Term.Pi("t", self, static _ => Term.Sort(Universe.Parameter("u")));
            return asType ? Term.Pi("motive", type, body, TermBinder.Implicit) : Term.Lambda("motive", type, body, TermBinder.Implicit);
        }
        // What the recursor asks for: the motive for each object that the constructor makes.
        Term Case(Term motive) => WithFields(asType: true, 0, [], values => motive[made[values]]);

        int type = Closed(Term.Type, nameof(fields)), makes = Closed(WithFields(asType: true, 0, [], _ => self), nameof(fields));
        int eliminates = Closed(Motive(motive => Term.Pi("mk", Case(motive), _ => Term.Pi("t", self, t => motive[t])), asType: true), nameof(fields));
        int rule = Closed(Motive(motive => Term.Lambda("mk", Case(motive), mk => WithFields(asType: false, 0, [], values => mk[values])), asType: false), nameof(fields));
        // All that can be wrong is asked before the first declaration is written, so that no part of a structure stays in the question.
        foreach ((string of, Term asks) in fields)
        {
            Declared(of.Length == 0 ? throw new ArgumentException("A field has no name.", nameof(fields)) : $"{name}.{of}", [], out _);
            if (Names(asks, n)) throw new ArgumentException($"The type of the field {of} names {name} itself.", nameof(fields));
        }
        string flags = LeanProfile.Renovated
            ? "\"hasEta\":true,\"hasLargeElim\":true,\"hasProjections\":true,\"isImpredicative\":false,\"isK\":false,\"isRec\":false"
            : "\"isRec\":false,\"isReflexive\":false";
        Line($"{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{n},\"isUnsafe\":false,\"levelParams\":[],\"name\":{maker},\"numFields\":{fields.Length},\"numParams\":0,\"type\":{makes}}}],"
            + $"\"recs\":[{{\"all\":[{n}],\"isUnsafe\":false,\"k\":false,\"levelParams\":[{level}],\"name\":{recursor},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,"
            + $"\"rules\":[{{\"ctor\":{maker},\"nfields\":{fields.Length},\"rhs\":{rule}}}],\"type\":{eliminates}}}],"
            + $"\"types\":[{{\"all\":[{n}],\"ctors\":[{maker}],{flags},\"isUnsafe\":false,\"levelParams\":[],\"name\":{n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type}}}]}}}}");
        for (int i = 0; i < fields.Length; i++)
        {
            int field = i;
            Definition($"{name}.{fields[i].Name}", Term.Pi("self", self, _ => fields[field].Type), Term.Lambda("self", self, of => Term.Projection(name, field, of)));
        }
        return self;

        Term WithFields(bool asType, int from, Term[] values, Func<Term[], Term> body)
        {
            if (from == fields.Length) return body(values);
            Term Rest(Term value) => WithFields(asType, from + 1, [.. values, value], body);
            (string of, Term type) = fields[from];
            return asType ? Term.Pi(of, type, Rest) : Term.Lambda(of, type, Rest);
        }
    }

    /// <summary>The question as an export, which every version of <c>lean4export</c>'s format reader can read on top of the library.</summary>
    public override string ToString() => _lines.ToString();

    internal Stream OpenRead() => new MemoryStream(Encoding.UTF8.GetBytes(_lines.ToString()));

    /// <summary>Whether a term has the constant of this name in it, in whatever way the name is written.</summary>
    private bool Names(Term term, int constant)
    {
        var open = new Stack<Term>([term]);
        var seen = new HashSet<Term>(ReferenceEqualityComparer.Instance);
        while (open.TryPop(out Term? at))
        {
            if (!seen.Add(at)) continue;
            if (at.Kind is Term.Shape.Constant or Term.Shape.Projection && Name(at.Name) == constant) return true;
            if (at.First is { } first) open.Push(first);
            if (at.Second is { } second) open.Push(second);
            if (at.Third is { } third) open.Push(third);
        }
        return false;
    }

    private void Line(string text) => _lines.Append(text).Append('\n');

    private static string Quoted(string text) => "\"" + JsonEncodedText.Encode(text) + "\"";

    private int Declared(string name, string[] universes, out string parameters)
    {
        ArgumentException.ThrowIfNullOrEmpty(name);
        ArgumentNullException.ThrowIfNull(universes);
        parameters = string.Join(',', Array.ConvertAll(universes, Name));
        return Name(name);
    }

    // ---- names and levels

    private int Name(string text)
    {
        if (text.Length == 0) return 0;
        if (_names.TryGetValue(text, out int line)) return line;
        if (!LeanName.TryParse(_known, text, out NameId id)) throw new ArgumentException($"'{text}' is not a well-formed Lean name.", nameof(text));
        return _names[text] = Name(id);
    }

    private int Name(NameId id)
    {
        if (_nameLines.TryGetValue(id.Value, out int line)) return line;
        _known.TryDecompose(id, out NameId prefix, out string? text, out long number);
        int under = Name(prefix);
        line = _nameLines.Count;
        _nameLines.Add(id.Value, line);
        string last = _known.TryGetLargeNumber(id, out string digits) ? digits : number.ToString(CultureInfo.InvariantCulture);
        Line(text is null ? $"{{\"in\":{line},\"num\":{{\"i\":{last},\"pre\":{under}}}}}" : $"{{\"in\":{line},\"str\":{{\"pre\":{under},\"str\":{Quoted(text)}}}}}");
        return line;
    }

    private int Level(Universe level)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        // A chain of successors is as long as the number is large.
        int above = 0;
        while (level.Kind == Universe.Shape.Successor)
        {
            level = level.First!;
            above++;
        }
        int at = level.Kind switch
        {
            Universe.Shape.Zero => 0,
            Universe.Shape.Parameter => One($"\"param\":{Name(level.Name!)}"),
            Universe.Shape.Max => One($"\"max\":[{Level(level.First!)},{Level(level.Second!)}]"),
            _ => One($"\"imax\":[{Level(level.First!)},{Level(level.Second!)}]"),
        };
        for (; above > 0; above--) at = One($"\"succ\":{at}");
        return at;

        int One(string body)
        {
            if (_levels.TryGetValue(body, out int known)) return known;
            Line($"{{\"il\":{_levels.Count + 1},{body}}}");
            _levels.Add(body, _levels.Count + 1);
            return _levels.Count;
        }
    }

    // ---- terms

    private int Closed(Term term, string parameter)
    {
        ArgumentNullException.ThrowIfNull(term, parameter);
        return new Writer(this).Write(term, out _);
    }

    private int One(string body)
    {
        if (_terms.TryGetValue(body, out int known)) return known;
        Line($"{{\"ie\":{_terms.Count},{body}}}");
        _terms.Add(body, _terms.Count);
        return _terms.Count - 1;
    }

    /// <summary>Writes one term, whose variables become numbers: how many binders lie between.</summary>
    private sealed class Writer(Question question)
    {
        private readonly Dictionary<Term, int> _depthOf = new(ReferenceEqualityComparer.Instance);

        // What was written below the binders that are open now. Each has its own, for the numbers of
        // variables differ below another one.
        private readonly Stack<Dictionary<Term, (int Line, int Outermost)>> _below = new([new Dictionary<Term, (int, int)>(ReferenceEqualityComparer.Instance)]);

        /// <param name="term">The term.</param>
        /// <param name="outermost">The depth of the outermost binder whose variable it uses, or a large number for none.</param>
        public int Write(Term term, out int outermost)
        {
            outermost = int.MaxValue;
            if (question._closed.TryGetValue(term, out int line)) return line;
            if (_below.Peek().TryGetValue(term, out (int Line, int Outermost) known))
            {
                outermost = known.Outermost;
                return known.Line;
            }
            RuntimeHelpers.EnsureSufficientExecutionStack();
            line = question.One(Body(term, ref outermost));
            if (outermost == int.MaxValue) question._closed.Add(term, line);
            else _below.Peek().Add(term, (line, outermost));
            return line;
        }

        private string Body(Term term, ref int outermost)
        {
            switch (term.Kind)
            {
                case Term.Shape.Variable:
                    if (!_depthOf.TryGetValue(term, out int depth))
                        throw new ArgumentException($"The variable {term.Name} is used outside of the binder that made it.");
                    outermost = depth;
                    return $"\"bvar\":{_depthOf.Count - 1 - depth}";
                case Term.Shape.Sort:
                    return $"\"sort\":{question.Level(term.Levels[0])}";
                case Term.Shape.Constant:
                {
                    var levels = new List<int>();
                    foreach (Universe level in term.Levels) levels.Add(question.Level(level));
                    return $"\"const\":{{\"name\":{question.Name(term.Name)},\"us\":[{string.Join(',', levels)}]}}";
                }
                case Term.Shape.Application:
                {
                    int function = Part(term.First!, ref outermost), argument = Part(term.Second!, ref outermost);
                    return $"\"app\":{{\"arg\":{argument},\"fn\":{function}}}";
                }
                case Term.Shape.Lambda or Term.Shape.Pi:
                {
                    int type = Part(term.First!, ref outermost), body = Inside(term, ref outermost);
                    return $"\"{(term.Kind == Term.Shape.Pi ? "forallE" : "lam")}\":{{\"binderInfo\":\"{Styles[(int)term.Style]}\",\"body\":{body},\"name\":{question.Name(term.Name)},\"type\":{type}}}";
                }
                case Term.Shape.Let:
                {
                    int type = Part(term.First!, ref outermost), value = Part(term.Third!, ref outermost), body = Inside(term, ref outermost);
                    return $"\"letE\":{{\"body\":{body},\"name\":{question.Name(term.Name)},\"nondep\":false,\"type\":{type},\"value\":{value}}}";
                }
                case Term.Shape.Projection:
                    return $"\"proj\":{{\"idx\":{term.Value},\"struct\":{Part(term.First!, ref outermost)},\"typeName\":{question.Name(term.Name)}}}";
                case Term.Shape.Number:
                    return $"\"natVal\":\"{term.Value}\"";
                default:
                    return $"\"strVal\":{Quoted(term.Name)}";
            }
        }

        private int Part(Term part, ref int outermost)
        {
            int line = Write(part, out int reached);
            outermost = Math.Min(outermost, reached);
            return line;
        }

        private int Inside(Term binder, ref int outermost)
        {
            int depth = _depthOf.Count;
            _depthOf.Add(binder.Bound!, depth);
            _below.Push(new Dictionary<Term, (int, int)>(ReferenceEqualityComparer.Instance));
            int line = Write(binder.Second!, out int reached);
            _below.Pop();
            _depthOf.Remove(binder.Bound!);
            // Its own variable is bound here.
            if (reached < depth) outermost = Math.Min(outermost, reached);
            else if (reached != depth && reached != int.MaxValue) throw new InvalidOperationException("A variable is used below its binder.");
            return line;
        }
    }
}
