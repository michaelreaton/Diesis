// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;

namespace Diesis.Proving;

/// <summary>A definition of Lean, as text and as the kernel has it.</summary>
/// <param name="Name">Its full name as it is written in Lean.</param>
/// <param name="About">The method it is the model of, for a reader.</param>
/// <param name="Parameters">Its parameters.</param>
/// <param name="Result">The type of what it gives.</param>
/// <param name="Body">What it gives.</param>
internal sealed record LeanDefinition(string Name, string About, IReadOnlyList<LeanBinder> Parameters, LeanTerm Result, LeanTerm Body)
{
    /// <summary>What a reader has to know about the parameters. Null when there is nothing.</summary>
    public string? Remark { get; init; }

    /// <summary>Whether it is a model without a memory. The text of these stays what it was, and with it the files that others keep beside their proofs.</summary>
    public bool IsWithoutMemory { get; init; }

    public LeanTerm Type => LeanTerm.Arrow(Parameters, Result);

    public LeanTerm Value => LeanTerm.Lambda(Parameters, Body);

    /// <summary>Adds the names of all constants in the definition.</summary>
    public void CollectNames(HashSet<string> names)
    {
        var seen = new HashSet<LeanTerm>(ReferenceEqualityComparer.Instance);
        var open = new Stack<LeanTerm>([Type, Value]);
        while (open.TryPop(out LeanTerm? term))
        {
            if (!seen.Add(term)) continue;
            switch (term)
            {
                case LeanNotation written: open.Push(written.Term); break;
                case LeanChoice choice: open.Push(choice.Term); break;
                case LeanRecord record: open.Push(record.Term); break;
                case LeanConst constant: names.Add(constant.Name); break;
                case LeanApplication application:
                    open.Push(application.Function);
                    open.Push(application.Argument);
                    break;
                case LeanLambda lambda:
                    open.Push(lambda.Binder.Type);
                    open.Push(lambda.Body);
                    break;
                case LeanLet let:
                    open.Push(let.Binder.Type);
                    open.Push(let.Value);
                    open.Push(let.Body);
                    break;
            }
        }
    }

    public string Write()
    {
        string body = Body.Write(2);
        // Lean goes down one choice in another by calls, and gives up after some hundred of them where nobody allows more. With what is written in a choice, fewer than a hundred can be too deep.
        int depth = DepthOf(body);
        string deep = depth < 50 || IsWithoutMemory ? "" : $"set_option maxRecDepth {1000 * ((depth * 16 / 1000) + 1)} in\n";
        return $"{deep}/-- {(Remark is null ? About : $"{About}. {Remark}").Replace("-/", "- /", StringComparison.Ordinal)} -/\ndef {Name}{WriteParameters()} : {Result.Write()} :=\n  {body}\n";
    }

    /// <summary>How many choices stand in one another in a text. Each <c>else if</c> is one more, though it is written no further to the right.</summary>
    private static int DepthOf(string body)
    {
        int deepest = 0, inChains = 0;
        var chains = new Stack<(int Indent, int Length)>();
        foreach (string line in body.Split('\n'))
        {
            ReadOnlySpan<char> text = line.AsSpan().TrimStart(' ');
            if (text.IsEmpty) continue;
            int indent = line.Length - text.Length, length = 0;
            // What stands as far to the left as a chain or further ends it, but for the next `else`.
            while (chains.TryPeek(out (int Indent, int Length) chain) && chain.Indent >= indent)
            {
                if (chain.Indent == indent && text.StartsWith("else", StringComparison.Ordinal)) length = chain.Length;
                inChains -= chains.Pop().Length;
            }
            if (text.StartsWith("else if ", StringComparison.Ordinal)) length++;
            chains.Push((indent, length));
            inChains += length;
            deepest = Math.Max(deepest, (indent / 2) + inChains);
        }
        return deepest;
    }

    /// <summary>The parameters with their types, and a blank before each.</summary>
    public string WriteParameters()
    {
        // Neighbours of one type share it: (x lo hi : BitVec 32).
        var parameters = new List<string>();
        for (int i = 0; i < Parameters.Count;)
        {
            string type = Parameters[i].Type.Write();
            string names = "";
            for (; i < Parameters.Count && Parameters[i].Type.Write() == type; i++) names += Parameters[i].Name + " ";
            parameters.Add($" ({names}: {type})");
        }
        return string.Concat(parameters);
    }
}

/// <summary>The structure of Lean for the fields of a struct or class.</summary>
internal sealed record LeanStructure(ModelRecord Record)
{
    public string Name => Record.Name;

    /// <summary>The type of each field.</summary>
    public IReadOnlyList<(string Name, LeanTerm Type)> Fields { get; } = [.. Record.Fields.Select(static f => (f.Name, LeanSyntax.TypeOf(f.Type)))];

    public string Write()
    {
        string about = Record.About + (Record.LeftOut.Count == 0 ? "" : ". Nothing is said here about: " + string.Join(", ", Record.LeftOut));
        about = char.ToUpperInvariant(about[0]) + about[1..];
        return $"/-- {about.Replace("-/", "- /", StringComparison.Ordinal)} -/\nstructure {Name} where\n"
            + string.Concat(Fields.Select(static f => $"  {f.Name} : {f.Type.Write()}\n"));
    }
}

/// <summary>Some methods that call each other, in one memory. The definition of one call of each is given what to call, a structure with a function for each of them.</summary>
internal sealed class MethodGroup
{
    private readonly MethodModel[] _models;
    private readonly Dictionary<CilMethod, ModelField> _fields = [];

    /// <param name="models">The models of the methods.</param>
    public MethodGroup(IEnumerable<MethodModel> models)
    {
        // The order says nothing about who has asked.
        _models = [.. models.OrderBy(static m => m.Name, StringComparer.Ordinal)];
        var names = new HashSet<string>();
        foreach (MethodModel model in _models)
        {
            string name = $"{model.Method.TypeName.Split('.', '<')[^1]}_{(model.Method.IsConstructor ? "new" : model.Method.Name)}";
            name = LeanNames.Fresh(string.Concat(name.Select(static c => char.IsAsciiLetterOrDigit(c) ? c : '_')).TrimStart('_', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9'), false, names);
            _fields.Add(model.Method, new ModelField(name, ModelType.MethodOf(model.Parameters.Select(static p => p.Type), model.Result), null));
        }
        Record = new ModelRecord(_models[0].Name + LeanNames.Group, $"What stands for {_models.Length.ToString(CultureInfo.InvariantCulture)} methods that call each other", [.. _models.Select(m => _fields[m.Method])], []);
    }

    /// <summary>The structure.</summary>
    public ModelRecord Record { get; }

    public IReadOnlyList<MethodModel> Models => _models;

    /// <summary>The function that stands for a method, or null for a method that is not one of these.</summary>
    public ModelField? FieldOf(CilMethod method) => _fields.GetValueOrDefault(method);

    /// <summary>The definitions of all of them, after one for a round of each loop and for one call of each.</summary>
    public IEnumerable<(MethodModel? Model, LeanDefinition Definition)> Write()
    {
        foreach (MethodModel model in _models)
            foreach (LeanDefinition definition in ModelWriter.Write(model, this)) yield return (null, definition);
        string none = _models[0].Name + LeanNames.NoCalls, each = _models[0].Name + LeanNames.OneCallOfEach;
        LeanTerm type = LeanTerm.Const(Record.Name);
        yield return (null, new LeanDefinition(none, $"The methods of `{Record.Name}` when no call is left", [], type, LeanSyntax.NoCalls(Record)));
        var self = new LeanBinder("self", type);
        yield return (null, new LeanDefinition(each, $"One call of each method of `{Record.Name}`, with `self` for the calls in it", [self], type, LeanSyntax.OneCallOfEach(Record, [.. _models.Select(static m => m.Name + LeanNames.OneCall)], self)));
        foreach (MethodModel model in _models)
        {
            var names = new HashSet<string>();
            LeanBinder[] parameters = [.. model.Parameters.Select(v => new LeanBinder(LeanNames.Fresh(v.Name ?? "x", v.Name is null, names), LeanSyntax.TypeOf(v.Type)))];
            yield return (model, new LeanDefinition(model.Name, ModelWriter.About(model), parameters, LeanSyntax.Outcome(model.Result), LeanSyntax.Together(Record, _fields[model.Method], none, each, [.. parameters.Select(LeanTerm.Variable)])));
        }
    }
}

/// <summary>
/// Writes the steps of a method as a definition. A value that is used more than once gets a name, at the last
/// place from which all its uses can be reached.
/// </summary>
internal sealed class ModelWriter
{
    private readonly StepPlace _root;
    private readonly string _name;
    private readonly string _method;

    /// <summary>The numbers of the loops around this part, the outer one first, as in <c>2.1.</c></summary>
    private readonly string _place;

    /// <summary>The type of the values with which this part ends: the result of the method, inside of a <c>Step</c> for each loop around it.</summary>
    private readonly LeanTerm _result;
    private readonly LeanTerm _methodResult;
    private readonly List<LeanDefinition> _written;
    private readonly HashSet<string> _names = [];
    private readonly HashSet<ModelValue> _used = [];
    private readonly Dictionary<ModelValue, LeanBinder> _binders = [];
    private readonly Dictionary<JoinStep, LeanBinder> _joins = [];
    private readonly Dictionary<StepPlace, List<ModelValue>> _named = [];

    /// <summary>For what rounds of loops go to: the name of its definition, the type of its result, and the loop in whose rounds it is.</summary>
    private readonly Dictionary<JoinStep, (string Name, LeanTerm Result, LoopStep? Scope, bool TakesSelf)> _rests;

    /// <summary>Whether this is what comes after loops.</summary>
    private bool _isRest;

    private ModelWriter(StepPlace root, string name, string place, string method, LeanTerm methodResult, List<LeanDefinition> written, Dictionary<JoinStep, (string Name, LeanTerm Result, LoopStep? Scope, bool TakesSelf)>? rests = null)
    {
        _root = root;
        _name = name;
        _place = place;
        _method = method;
        _methodResult = methodResult;
        _result = ResultIn(root);
        _written = written;
        _rests = rests ?? [];
    }

    /// <summary>The definition for a method, after one for a round of each loop in it.</summary>
    /// <param name="model">The model of the method.</param>
    /// <param name="group">The methods that call each other, of which this is one. The last definition is then one call of it.</param>
    public static IReadOnlyList<LeanDefinition> Write(MethodModel model, MethodGroup? group = null)
    {
        CilMethod method = model.Method;
        var written = new List<LeanDefinition>();
        new ModelWriter(model.Root, model.Name, "", About(model), LeanSyntax.TypeOf(model.Result), written) { _itself = group is null && CodeModels.CalledBy(model.Root).Contains(method) ? method : null, _group = group, _end = model.Result }.Run(model.Parameters);
        string[] tested = [.. Tested(model)];
        if (tested.Length > 0) written[^1] = written[^1] with { Remark = string.Join(". ", tested) };
        return model.IsInMemory ? written : [.. written.Select(static d => d with { IsWithoutMemory = true })];
    }

    /// <summary>Which method a definition is the model of, for a reader.</summary>
    internal static string About(MethodModel model)
    {
        CilMethod method = model.Method;
        string text = method.Assembly.CompilerNames.AboutOf(method.Handle) is { } lambda ? char.ToUpperInvariant(lambda[0]) + lambda[1..] : (method.IsConstructor ? $"`new {method.TypeName}(" : $"`{(method.Signature.ReturnType.Is(System.Reflection.Metadata.PrimitiveTypeCode.Void) ? "void" : method.Signature.ReturnType.Text)} {method.TypeName}.{method.Name}(")
            + string.Join(", ", method.Signature.ParameterTypes.Zip(method.ParameterNames(), static (t, n) => n is null ? t.Text : $"{t.Text} {n}")) + ")`";
        if (method.Functions.Count > 0)
            text += " where " + string.Join(" and ", method.Functions.Select(f => $"{method.ParameterNames()[f.Parameter] ?? $"argument {f.Parameter + 1}"} is {(f.Method.Assembly.CompilerNames.AboutOf(f.Method.Handle) ?? $"`{f.Method.Display}`")}"));
        if (method.KnownTypes.Count > 0)
            text += " where " + string.Join(" and ", method.KnownTypes.Select(t => $"{method.ParameterNames()[t.Parameter] ?? $"argument {t.Parameter + 1}"} is `typeof({t.Type.Display})`"));
        if (method.On is { } below) text += $" on an object of `{below.Text}`";
        if (!model.IsInMemory) return text;
        string[] types = [.. AnyClass.ParametersOf(method).Select(static p => $"`{AnyClass.NameOf(p)}`")];
        string[] structs = [.. StandIns.In(method.Context.OfType.Concat(method.TypeArguments)).Select(static t => $"`{AnyClass.Shown(t.Text)}`").Distinct()];
        if (method.Arrivals is { IsOfUser: false }) text += ", for a use of which it is known what comes to its calls,";
        return AnyClass.Shown(text) + (types.Length == 0 ? " in a memory" : $" in a memory, for any {(types.Length == 1 ? "class" : "classes")} {string.Join(" and ", types)}")
            + string.Concat(structs.Select(static s => $", where {s} is any struct without a field that has the interfaces in its name and no others"));
    }

    /// <summary>What <c>none</c> stands for in a parameter that is an <c>object</c> in the code.</summary>
    public static IEnumerable<string> Tested(MethodModel model)
    {
        // With one memory a parameter is what the code says.
        for (int i = 0; i < model.Inputs.Count && !model.IsOfTest && !model.IsInMemory; i++)
        {
            CodeParameter parameter = model.Method.Parameters[i];
            if (!parameter.IsTested || model.Inputs[i] is not { } input) continue;
            string name = $"`{parameter.Name ?? $"argument {i + 1}"}`", type = $"`{parameter.Type.Text}`";
            yield return input.Type.Element!.IsOptional ? $"For {name}, `none` is null, and `some none` is any object that is not of the type {type}"
                : $"For {name}, `none` is null or any object that is not of the type {type}";
        }
    }

    /// <summary>The definition with a second name that asks for what the model rests on. Without that the first one is wrong.</summary>
    public static LeanDefinition WithCondition(MethodModel model, LeanDefinition plain)
    {
        var names = new HashSet<string>(plain.Parameters.Select(static p => p.Name));
        ModelCondition[] asked = [.. model.Conditions()];
        LeanBinder[] conditions = [.. asked.Select(c => new LeanBinder(LeanNames.Fresh("_" + c.Name, asked.Count(o => o.Name == c.Name) > 1, names), c.InLean))];
        return new LeanDefinition(plain.Name + LeanNames.When, $"{plain.About} for calls in which {string.Join(", and ", asked.Select(static c => c.InWords("`")))}",
            [.. plain.Parameters, .. conditions], plain.Result, LeanTerm.Apply(LeanTerm.Const(plain.Name), [.. plain.Parameters.Select(LeanTerm.Variable)]));
    }

    /// <summary>A value as a function of some variables. It is no model of a method, and stands in a proof.</summary>
    /// <param name="around">Variables that have a name already.</param>
    /// <param name="variables">The variables of the function.</param>
    /// <param name="value">What it gives.</param>
    public static LeanTerm Function(IEnumerable<(ModelValue Variable, LeanBinder Binder)> around, IReadOnlyList<ModelValue> variables, ModelValue value)
    {
        var writer = new ModelWriter(new StepPlace(null) { Step = new ReturnStep(value) }, "", "", "", LeanSyntax.TypeOf(value.Type), []) { _isPlain = true };
        foreach ((ModelValue variable, LeanBinder binder) in around)
        {
            writer._binders.Add(variable, binder);
            writer._names.Add(binder.Name);
        }
        writer.PlaceNames();
        LeanBinder[] parameters = [.. variables.Select(v => writer.Bind(v, "x"))];
        LeanTerm body = writer.Write(writer._root);
        return parameters.Length == 0 ? body : LeanTerm.Lambda(parameters, body);
    }

    /// <summary>The method, when it calls itself.</summary>
    private CilMethod? _itself;

    /// <summary>The type of what the method gives.</summary>
    private ModelType _end = ModelType.Unit;

    /// <summary>The methods that call each other, when it is one of these.</summary>
    private MethodGroup? _group;

    /// <summary>What one call of such a method has in place of the method, or of all of these.</summary>
    private LeanBinder? _self;

    /// <summary>What a definition for a part of the method gets: the types of the method itself, when it calls itself.</summary>
    private LeanTerm? _typeOfSelf;

    /// <summary>Whether <see cref="_self"/> is used.</summary>
    private bool _usesSelf;

    /// <summary>Whether this is a round of a loop, or what comes after loops.</summary>
    private bool IsPart => _place.Length > 0 || _isRest;

    /// <summary>The variable that stands for the method, or for all of the group.</summary>
    private LeanTerm Self()
    {
        _usesSelf = true;
        return LeanTerm.Variable(_self!);
    }

    /// <summary>Whether something in a part needs what stands for the method.</summary>
    private bool CallsSelf(StepPlace root) => MethodTranslator.EveryPlace(root).Any(p => p.Step switch
    {
        CallStep => _itself is not null && MethodTranslator.IsOfItself(p.Step, _itself),
        MemoryCallStep { Unknown: null } call => call.Method.Equals(_itself) || _group?.FieldOf(call.Method) is not null,
        GoStep { Join.IsForRounds: true } go => _rests.TryGetValue(go.Join, out var rest) && rest.TakesSelf,
        _ => false,
    });

    /// <summary>Writes a part of the method as a definition of its own.</summary>
    /// <returns>Whether its first parameter is what stands for the method.</returns>
    private bool Run(ModelWriter part, IReadOnlyList<ModelValue> variables)
    {
        (part._itself, part._group, part._end, part._typeOfSelf) = (_itself, _group, _end, _typeOfSelf);
        part.Run(variables);
        return part._usesSelf;
    }

    /// <summary>Whether the result is written as it is, and not as the end of a method.</summary>
    private bool _isPlain;

    private void Run(IReadOnlyList<ModelValue> variables)
    {
        PlaceNames();
        LeanTerm[] types = [.. variables.Select(static v => LeanSyntax.TypeOf(v.Type))];
        if (_itself is not null) _typeOfSelf ??= LeanSyntax.TypeOfItself(types, _methodResult);
        else if (_group is not null) _typeOfSelf ??= LeanTerm.Const(_group.Record.Name);
        if (_typeOfSelf is not null && !(IsPart && !CallsSelf(_root))) _self = new LeanBinder(LeanNames.Fresh("self", false, _names), _typeOfSelf);
        LeanBinder[] parameters = [.. variables.Select(p => Bind(p, "x"))];
        LeanTerm body = Write(_root);
        if (IsPart)
        {
            if (_usesSelf) parameters = [_self!, .. parameters];
        }
        else if (_self is not null)
        {
            string one = _name + LeanNames.OneCall;
            _written.Add(new LeanDefinition(one, $"One call of {_method}, with `{_self.Name}` for the calls in it", [_self, .. parameters], LeanSyntax.Outcome(_result), body));
            // The methods of a group are defined together.
            if (_group is not null) return;
            var names = new HashSet<string>();
            parameters = [.. variables.Select(v => new LeanBinder(LeanNames.Fresh(v.Name ?? "x", v.Name is null, names), LeanSyntax.TypeOf(v.Type)))];
            body = LeanSyntax.Recursion(types, _result, LeanTerm.Const(one), LeanSyntax.All(types, [.. parameters.Select(LeanTerm.Variable)]));
        }
        _written.Add(new LeanDefinition(_name, _isRest ? $"What comes after loops{(_place.Length == 0 ? "" : $" in a round of loop {_place[..^1]}")} in {_method}" : _place.Length == 0 ? _method : $"One round of loop {_place[..^1]} in {_method}", parameters, LeanSyntax.Outcome(_result), body));
    }

    // ---- loops ----------------------------------------------------------------------------

    private static LeanTerm[] TypesOf(LoopStep loop) => [.. loop.State.Select(static v => LeanSyntax.TypeOf(v.Variable.Type))];

    private LeanTerm ResultIn(StepPlace root)
        => root.Root.Loop is { } loop ? LeanSyntax.Step(LeanSyntax.TypeOfAll(TypesOf(loop)), ResultIn(loop.Outside)) : _methodResult;

    /// <summary>The result of the method as the result of a round. It leaves all loops around this place.</summary>
    private LeanTerm Leaving(StepPlace root, LoopStep? until, LeanTerm? value)
    {
        if (root.Root.Loop is not { } loop || loop == until) return value ?? LeanSyntax.Nothing;
        return LeanSyntax.Done(LeanSyntax.TypeOfAll(TypesOf(loop)), ResultIn(loop.Outside), Leaving(loop.Outside, until, value));
    }

    private LeanTerm Write(NextStep next)
    {
        LeanTerm[] types = TypesOf(next.Loop);
        LeanTerm state = LeanSyntax.Next(LeanSyntax.TypeOfAll(types), ResultIn(next.Loop.Outside), LeanSyntax.All(types, [.. next.Arguments.Select(Write)]));
        return LeanSyntax.Value(_result, Leaving(_root, next.Loop, state));
    }

    private LeanTerm Write(LoopStep loop)
    {
        int number = _written.Count(d => d.Name.StartsWith(_name + ".loop", StringComparison.Ordinal) && !d.Name.AsSpan(_name.Length + 1).Contains('.')) + 1;
        string place = _place + number.ToString(CultureInfo.InvariantCulture);
        string name = $"{_name}.loop{number.ToString(CultureInfo.InvariantCulture)}";
        bool takesSelf = Run(new ModelWriter(loop.Round, name, place + ".", _method, _methodResult, _written, _rests), [.. loop.Kept.Concat(loop.State).Select(static v => v.Variable)]);
        LeanTerm round = LeanTerm.Apply(LeanTerm.Const(name), [.. takesSelf ? [Self()] : Array.Empty<LeanTerm>(), .. loop.Kept.Select(v => Write(v.Value))]);
        LeanTerm[] types = TypesOf(loop);
        // A round can need a parameter of the method that is called s, too.
        string state = _names.Contains("s") ? LeanNames.Fresh("s", true, _names) : "s";
        return LeanSyntax.Loop(types, _result, round, LeanSyntax.All(types, [.. loop.State.Select(v => Write(v.Value))]), state);
    }

    private LeanBinder Bind(ModelValue variable, string wish)
    {
        // Lean asks for this mark on a name that is not used.
        string mark = _used.Contains(variable) ? "" : "_";
        var binder = new LeanBinder(LeanNames.Fresh(mark + (variable.Name ?? wish), variable.Name is null, _names), LeanSyntax.TypeOf(variable.Type));
        _binders.Add(variable, binder);
        return binder;
    }

    // ---- which values get a name, and where -----------------------------------------------

    /// <summary>So many changes of a memory stand in one another at most. Lean reads what stands in brackets by calls, and gives up after some hundred of them.</summary>
    private const int MostChanges = 64;

    private void PlaceNames()
    {
        // Every use of a value: by a step, at its place, or by another value.
        var uses = new Dictionary<ModelValue, int>();
        var places = new Dictionary<ModelValue, StepPlace>();
        // In how many others a value stands, up to one with a name.
        var around = new Dictionary<ModelValue, int>();
        var open = new Stack<StepPlace>([_root]);
        while (open.TryPop(out StepPlace? place))
        {
            foreach (ModelValue value in place.Step.Values) Use(value, place, 0);
            // What rounds go to is written as a definition of its own.
            foreach (StepPlace next in place.Step is JoinStep { IsForRounds: true } join ? [join.Rest] : place.Step.Places) open.Push(next);
        }

        // A value is made after its arguments, so with the last one first, all uses of a value are known when it is its turn.
        var waiting = new SortedSet<ModelValue>(places.Keys, Comparer<ModelValue>.Create(static (a, b) => b.Id.CompareTo(a.Id)));
        while (waiting.Min is { } value)
        {
            waiting.Remove(value);
            StepPlace place = places[value];
            // A field is as short as a name, and so is a number.
            bool isNamed = value.Arguments.Count > 0 && value.Operation is not (ModelOperation.Part or ModelOperation.Real) && (uses[value] > 1 || (value.Type == ModelType.Memory && around[value] >= MostChanges));
            if (isNamed)
            {
                if (!_named.TryGetValue(place, out List<ModelValue>? here)) _named.Add(place, here = []);
                here.Add(value);
            }
            foreach (ModelValue argument in value.Arguments)
            {
                Use(argument, place, isNamed ? 1 : around[value] + 1);
                waiting.Add(argument);
            }
        }

        void Use(ModelValue value, StepPlace place, int within)
        {
            _used.Add(value);
            around[value] = Math.Max(around.GetValueOrDefault(value), within);
            uses[value] = uses.GetValueOrDefault(value) + 1;
            places[value] = places.TryGetValue(value, out StepPlace? known) ? StepPlace.Common(known, place) : place;
        }
    }

    // ---- writing --------------------------------------------------------------------------

    private LeanTerm Write(StepPlace place)
    {
        var lets = new List<(LeanBinder Binder, LeanTerm Value)>();
        if (_named.TryGetValue(place, out List<ModelValue>? named))
        {
            // Arguments first.
            for (int i = named.Count - 1; i >= 0; i--)
            {
                LeanTerm value = Compose(named[i]);
                lets.Add((Bind(named[i], "v"), value));
            }
        }

        LeanTerm result = Write(place.Step);
        for (int i = lets.Count - 1; i >= 0; i--) result = LeanTerm.Let(lets[i].Binder, lets[i].Value, result);
        return result;
    }

    private LeanTerm Write(ModelStep step)
    {
        switch (step)
        {
            case ReturnStep { Result: { } plain } when _isPlain:
                return Write(plain);

            case ReturnStep end:
                return LeanSyntax.Value(_result, Leaving(_root, null, end.Result is null ? null : Write(end.Result)));

            case StopStep:
                return LeanSyntax.NoEnd(_result);

            case NextStep next:
                return Write(next);

            case LoopStep loop:
                return Write(loop);

            case ThrowStep fail:
                return LeanSyntax.Throws(_result, fail.Exception);

            case ChoiceStep choice:
            {
                Func<LeanTerm, LeanTerm, LeanTerm> ask = Question(choice.Condition, LeanSyntax.Outcome(_result));
                LeanTerm first = Write(choice.First);
                return ask(first, Write(choice.Second));
            }

            case CallStep call:
            {
                LeanTerm called = _self is not null && MethodTranslator.IsOfItself(call, _itself!)
                    ? LeanTerm.Apply(Self(), LeanSyntax.All([.. call.Arguments.Select(static a => LeanSyntax.TypeOf(a.Type))], [.. call.Arguments.Select(Write)]))
                    : LeanTerm.Apply(LeanTerm.Const(call.Function?.Name ?? LeanNames.Of(call.Method!)), [.. call.Arguments.Select(Write)]);
                // The last call of a method is its result.
                if (_root.Root.Loop is null && call.Rest.Step is ReturnStep last && LeanSyntax.TypeOf(call.Result.Type) is var type
                    && type.Write() == _methodResult.Write() && (last.Result is null || last.Result == call.Result))
                    return called;
                LeanBinder result = call.Result.Type == ModelType.Unit || !_used.Contains(call.Result) ? new LeanBinder("_", LeanSyntax.TypeOf(call.Result.Type)) : Bind(call.Result, "r");
                return LeanSyntax.Then(call.Result.Type, _result, called, result, Write(call.Rest));
            }

            case MemoryCallStep call:
            {
                LeanTerm[] types = [.. call.Arguments.Select(static a => LeanSyntax.TypeOf(a.Type))], given = [.. call.Arguments.Select(Write)];
                LeanTerm called = call.Unknown is { } unknown ? LeanSyntax.Unknown(LeanSyntax.TypeOf(call.Result.Type), unknown, types[1..], given, call.Written is null ? null : [.. call.Written.Select(Write)])
                    : call.Method.Equals(_itself) ? LeanTerm.Apply(Self(), LeanSyntax.All(types, given))
                    : _group?.FieldOf(call.Method) is { } field ? LeanSyntax.CallOf(_group.Record, field, Self(), given)
                    : LeanTerm.Apply(LeanTerm.Const(LeanNames.OfInMemory(call.Method)), given);
                if (call.KeepsAll) called = LeanSyntax.KeepingAll(LeanSyntax.TypeOf(call.Result.Type), called, given[0], LeanNames.Fresh("m", true, _names));
                if (call.Untouched.Count > 0) called = LeanSyntax.Keeping(LeanSyntax.TypeOf(call.Result.Type), called, given[0], call.Untouched.Select(u => (Write(u.Object), u.First, u.Count)), LeanNames.Fresh("m", true, _names));
                // The last call of a method is its end.
                bool isLeft = call.LeavesException && _root.Root.Loop is null;
                if (isLeft && call.Next.Step is ReturnStep { Result: { Operation: ModelOperation.EndValue } end } && end.Arguments[^1] == call.Memory && end.Type.Element == call.Result.Type
                    && (end.Arguments.Count == 1 || end.Arguments[0] == call.Result)) return called;
                LeanTerm next = After(call.Result, "r", call.Memory, call.Next);
                return LeanSyntax.AndThen(LeanSyntax.TypeOf(call.Result.Type), _result, called, next, isLeft ? null : After(call.Exception, "e", call.MemoryOfFailed, call.Failed),
                    LeanSyntax.Value(_result, Leaving(_root, null, LeanSyntax.Of(new ModelValue(ModelOperation.EndLost, _end, [], 0, null, 0), []))));

                LeanTerm After(ModelValue result, string wish, ModelValue memory, StepPlace place)
                {
                    LeanBinder first = result.Type == ModelType.Unit || !_used.Contains(result) ? new LeanBinder("_", LeanSyntax.TypeOf(result.Type)) : Bind(result, wish);
                    LeanBinder second = _used.Contains(memory) ? Bind(memory, "m") : new LeanBinder("_", LeanSyntax.TypeOf(memory.Type));
                    return LeanTerm.Lambda([first, second], Write(place));
                }
            }

            case JoinStep { IsForRounds: true } join:
            {
                int number = _written.Count(d => d.Name.StartsWith(_name + ".rest", StringComparison.Ordinal) && !d.Name.AsSpan(_name.Length + 1).Contains('.')) + 1;
                string name = $"{_name}.rest{number.ToString(CultureInfo.InvariantCulture)}";
                bool takesSelf = Run(new ModelWriter(join.Joined, name, _place, _method, _methodResult, _written, _rests) { _isRest = true }, join.Parameters);
                _rests.Add(join, (name, _result, _root.Root.Loop, takesSelf));
                return Write(join.Rest);
            }

            case GoStep { Join.IsForRounds: true } go:
            {
                (string name, LeanTerm given, LoopStep? scope, bool takesSelf) = _rests[go.Join];
                LeanTerm rest = LeanTerm.Apply(LeanTerm.Const(name), [.. takesSelf ? [Self()] : Array.Empty<LeanTerm>(), .. go.Arguments.Select(Write)]);
                if (_root.Root.Loop == scope) return rest;
                var result = new LeanBinder(LeanNames.Fresh("r", true, _names), given);
                return LeanSyntax.Then(given, _result, rest, result, LeanSyntax.Value(_result, Leaving(_root, scope, LeanTerm.Variable(result))));
            }

            case JoinStep join:
            {
                LeanTerm outcome = LeanSyntax.Outcome(_result);
                LeanBinder[] parameters = [.. join.Parameters.Select(p => Bind(p, "a"))];
                LeanTerm joined = Write(join.Joined);
                var binder = new LeanBinder(LeanNames.Fresh("next", true, _names), LeanTerm.Arrow(parameters, outcome));
                _joins.Add(join, binder);
                return LeanTerm.Let(binder, LeanTerm.Lambda(parameters, joined), Write(join.Rest));
            }

            case GoStep go:
                return LeanTerm.Apply(LeanTerm.Variable(_joins[go.Join]), [.. go.Arguments.Select(Write)]);

            default:
                throw new InvalidOperationException($"A model with an unfinished step {step.GetType().Name}.");
        }
    }

    private LeanTerm Write(ModelValue value) => _binders.TryGetValue(value, out LeanBinder? binder) ? LeanTerm.Variable(binder) : Compose(value);

    private LeanTerm Compose(ModelValue value)
    {
        if (value is { Operation: ModelOperation.Variable, Type.Kind: ModelTypeKind.Opaque }) throw new NotModeledException("a text that is not known");
        if (value.Operation == ModelOperation.Variable) throw new InvalidOperationException("A variable is used outside of its range.");
        if (value.Operation == ModelOperation.Select)
            return Question(value.Arguments[0], LeanSyntax.TypeOf(value.Type))(Write(value.Arguments[1]), Write(value.Arguments[2]));
        return LeanSyntax.Of(value, [.. value.Arguments.Select(Write)], Write);
    }

    /// <summary>An <c>if</c> that waits for its two branches.</summary>
    private Func<LeanTerm, LeanTerm, LeanTerm> Question(ModelValue condition, LeanTerm type)
    {
        if (condition.Operation == ModelOperation.Equal && !_binders.ContainsKey(condition))
        {
            LeanTerm a = Write(condition.Arguments[0]);
            LeanTerm b = Write(condition.Arguments[1]);
            return (first, second) => LeanSyntax.IfEqual(type, condition.Arguments[0].Type, a, b, first, second);
        }
        if (condition.Operation == ModelOperation.InRange && !_binders.ContainsKey(condition))
        {
            LeanTerm index = Write(condition.Arguments[0]);
            LeanTerm array = Write(condition.Arguments[1]);
            return (first, second) => LeanSyntax.IfInRange(type, condition.Arguments[1].Type, index, array, first, second);
        }
        LeanTerm question = Write(condition);
        return (first, second) => LeanSyntax.If(type, question, first, second);
    }
}
