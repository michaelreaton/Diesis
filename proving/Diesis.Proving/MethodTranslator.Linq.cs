// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>A LINQ pipeline that nothing has walked yet.</summary>
/// <param name="Source">The place of the array or list that it begins with. What is there counts when it is walked, and not when it is made.</param>
/// <param name="Steps">
/// The steps, each with its letter and with what it was given: a delegate, a number, or nothing. Besides those of <see cref="PipelineShape.Steps"/> there are <c>O</c> for <c>OrderBy</c> and <c>Order</c>, <c>P</c> for
/// <c>ThenBy</c>, <c>o</c> and <c>p</c> for the same with the largest first, and <c>R</c> for <c>Reverse</c>.
/// </param>
/// <param name="Types">The type of the elements of the source, and then what each <c>Select</c> gives.</param>
/// <param name="Keys">For each step that has one, the type of the keys.</param>
internal sealed record LinqPipeline(ModelValue Source, IReadOnlyList<(char Kind, ModelValue? Argument)> Steps, IReadOnlyList<CilType> Types, IReadOnlyList<CilType> Keys)
{
    /// <summary>The steps that need all elements before they can give the first one.</summary>
    public const string OfAll = "OoPpR";

    /// <summary>The letters of the steps.</summary>
    public string Letters => string.Concat(Steps.Select(static s => s.Kind));

    /// <summary>The places that it refers to: that of the source, and those of the objects of its delegates.</summary>
    public IEnumerable<ModelPlace> Places => Steps.Select(static s => s.Argument is { Function: not null, Arguments: [var target, ..] } ? target.Place : null).Prepend(Source.Place).OfType<ModelPlace>();
}

/// <remarks>
/// <c>Where</c>, <c>Select</c> and the like do nothing until something asks for the elements, and then each element goes through all steps before the next one is read. So a pipeline is a value
/// here that remembers where it begins and what its steps are, and a method that ends it is a call of the method that <see cref="LinqPipelines"/> writes for such a pipeline.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>The shortest array of numbers that .NET may add in several sums at once: four times the shortest vector.</summary>
    private const int ShortestInLanes = 16;

    /// <summary>A pipeline with other places for its source and for the objects of its delegates.</summary>
    private ModelValue WithPlaces(LinqPipeline pipeline, Func<ModelValue?, ModelValue?> place)
        => _values.Pipeline(pipeline with { Source = place(pipeline.Source)!, Steps = [.. pipeline.Steps.Select(s => (s.Kind, s.Argument is { } given && IsFunction(given) ? On(given, place(ObjectOf(given))) : s.Argument))] });

    /// <summary>The type of the elements of an array's or list's interface, or of what a query with an order is.</summary>
    private static CilType? ElementOfQuery(CilType type)
        => CodeTypes.ElementOfList(type) ?? (type.Kind == CilTypeKind.Generic && type.Element is { Text: "System.Linq.IOrderedEnumerable`1", Assembly: { } from } known && from.Resolve(known.Handle).Assembly.Name == "System.Linq"
            ? type.Arguments[0] : null);

    /// <summary>How .NET compares two keys of a type, or null for a type that has an order of its own, or none.</summary>
    private static KeyOrder? OrderOf(CilType key) => CodeTypes.Underlying(key) switch
    {
        { Kind: CilTypeKind.Primitive, Primitive: var code } => code switch
        {
            PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 => KeyOrder.Signed,
            PrimitiveTypeCode.Byte or PrimitiveTypeCode.UInt16 or PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.Char => KeyOrder.Unsigned,
            PrimitiveTypeCode.Boolean => KeyOrder.Bool,
            PrimitiveTypeCode.Double => KeyOrder.Double,
            PrimitiveTypeCode.Single => KeyOrder.Single,
            _ => null,
        },
        var other when IsWideType(other) => other.Text == "System.Int128" ? KeyOrder.Signed : KeyOrder.Unsigned,
        var other => CodeTypes.Of(other) == ModelType.Decimal ? KeyOrder.Decimal : null,
    };

    /// <summary>Whether a lambda gives back what it is given, as in <c>OrderBy(x => x)</c>, so that it need not be called.</summary>
    private bool GivesItsElement(ModelValue lambda) => _models(lambda.Function!) is { Root.Step: ReturnStep { Result: { } result } } model && result == model.Inputs[^1] && OnlyCalculates(lambda.Function!);

    /// <summary>
    /// Whether the code of a lambda does nothing but calculate with the number that it is given. Only such a lambda may be left out. Whatever else a model takes for granted, such as a class, a field that is not null or a
    /// dictionary with the usual keys, is looked at where the method is called.
    /// </summary>
    private static bool OnlyCalculates(CilMethod lambda)
    {
        int element = lambda.Parameters.Count - 1;
        return element >= 0 && !lambda.Parameters[element].IsPlace && OrderOf(lambda.Parameters[element].Type) is not null && lambda.CodeToFollow() is { Length: > 0 } code && code.All(i => i.Operation switch
        {
            (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3) or ILOpCode.Ldarg_s or ILOpCode.Ldarg => CilStack.ArgumentOf(i) == element,
            (>= ILOpCode.Ldloc_0 and <= ILOpCode.Stloc_3) or ILOpCode.Ldloc_s or ILOpCode.Ldloc or ILOpCode.Stloc_s or ILOpCode.Stloc or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ret => true,
            >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8 => true,
            ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor or ILOpCode.Not or ILOpCode.Neg or ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un => true,
            (>= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8) or ILOpCode.Conv_u2 or ILOpCode.Conv_u1 or ILOpCode.Conv_r_un => true,
            ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un => true,
            _ => i.IsBranch,
        });
    }

    /// <summary>Whether a lambda of a query can fail, change something or not end.</summary>
    private bool HasEffectIn(LinqPipeline query) => query.Steps.Any(s => s.Argument is { } given && IsFunction(given) && HasEffect(_models(given.Function!)));

    /// <summary>
    /// A query up to its last order is walked here, and the elements are sorted. The rest of the query then begins with a new array. With <c>ThenBy</c>, .NET compares the first key and then the next. To sort by the last key
    /// first, and then by the ones before it, gives the same, since elements with equal keys stay as they stand. Nobody else ever sees this array, and no lambda changes anything. So it may have objects of the first one in it.
    /// </summary>
    private LinqPipeline WithoutOrder(LinqPipeline query, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        while (query.Letters.IndexOfAny([.. LinqPipeline.OfAll]) is >= 0 and var first)
        {
            int end = first + 1;
            if (query.Steps[first].Kind != 'R')
                while (end < query.Steps.Count && query.Steps[end].Kind is 'P' or 'p') end++;
            int types = 1 + query.Letters[..first].Count(static k => k == 'S');
            CilType element = query.Types[types - 1], array = new(CilTypeKind.Array, element.Text + "[]") { Element = element };
            ModelValue content = Walked(query with { Steps = [.. query.Steps.Take(first)], Types = [.. query.Types.Take(types)], Keys = [] }, ref place), sorted = content;
            if (query.Steps[first].Kind == 'R') sorted = _values.Reverse(content);
            for (int i = end - 1; i >= first && query.Steps[first].Kind != 'R'; i--)
            {
                (char kind, ModelValue? function) = query.Steps[i];
                CilType key = query.Keys[i - first];
                ModelValue keys = sorted;
                if (function is not null && !GivesItsElement(function))
                {
                    Make(sorted, array, instruction, state);
                    keys = Walked(new LinqPipeline(Pop(state, instruction), [('S', function)], [element, key], []), ref place);
                }
                sorted = _values.Sort(OrderOf(key)!.Value, kind is 'o' or 'p', keys, sorted);
            }
            Make(sorted, array, instruction, state);
            query = new LinqPipeline(Pop(state, instruction), [.. query.Steps.Skip(end)], [.. query.Types.Skip(types - 1)], [.. query.Keys.Skip(query.Steps[first].Kind == 'R' ? 0 : end - first)]);
        }
        return query;

        ModelValue Walked(LinqPipeline part, ref StepPlace? place)
        {
            if (part.Steps.Count == 0) return Read(state, part.Source, instruction);
            if (!Walk(part, PipelineEnd.ToArray, false, false, instruction, state, ref place)) throw new InvalidOperationException("A walk has no place for its steps.");
            return Read(state, Pop(state, instruction), instruction);
        }
    }

    /// <summary>Calls the method that walks a query without an order.</summary>
    /// <param name="query">The query.</param>
    /// <param name="end">How it ends.</param>
    /// <param name="isAboutNumbers">Whether the end adds or compares numbers.</param>
    /// <param name="isOfList">Whether the source is an array or a list for .NET, too, or a text, and nothing that was put in order. Only the average of numbers asks for it, and a text has none.</param>
    /// <param name="instruction">The call of the end.</param>
    /// <param name="state">What the variables and the stack hold.</param>
    /// <param name="place">Where the next step goes.</param>
    private bool Walk(LinqPipeline query, PipelineEnd end, bool isAboutNumbers, bool isOfList, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType last = query.Types[^1];
        string steps = query.Letters;
        int[] order = LinqPipelines.OrderOf(steps);
        var shape = new PipelineShape(string.Concat(order.Select(i => steps[i])), end, isAboutNumbers && last.Kind == CilTypeKind.Primitive ? last.Primitive : null, isAboutNumbers && last.Kind != CilTypeKind.Primitive,
            KeepsPlace: end is PipelineEnd.Last or PipelineEnd.LastOrDefault or PipelineEnd.Single or PipelineEnd.SingleOrDefault && !steps.Contains('S') && last.IsReference && !last.Is(PrimitiveTypeCode.String),
            IsNoList: !isOfList && end == PipelineEnd.Average && steps.Length == 0 && last.Primitive is not (PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64));
        if (shape.LeavesOutSelect && query.Steps.Any(static s => s.Argument is { } given && IsFunction(given) && !OnlyCalculates(given.Function!))) shape = shape with { AsksSelect = true };
        CilMethod walk = _assembly.Library.PipelineOf(shape, [.. query.Types.Take(shape.TypeParameters)]);
        Push(state, query.Source);
        foreach (int i in order)
            if (query.Steps[i].Argument is { } given) Push(state, given);
        return Call(walk, false, instruction, state, ref place, isInstead: true);
    }

    /// <summary>A call of a method of LINQ over an array, a list or a pipeline. Null when it is of anything else.</summary>
    private bool? CallOfLinq(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        // From .NET 11 on, the compiler takes the methods for spans for Max and Min of an array, and makes the array a span for them.
        bool isOfSpan = IsOfSpan(callee);
        // A new text of all characters that a query gives.
        bool isJoined = callee is { TypeName: "System.String", Name: "Concat", TypeArguments: [var letter], Assembly.Name: "System.Private.CoreLib" } && letter.Is(PrimitiveTypeCode.Char) && state.Stack is [.., { Pipeline: not null }];
        if (!isOfSpan && !isJoined && (callee.TypeName != "System.Linq.Enumerable" || callee.Assembly.Name != "System.Linq")) return null;
        // It gives back what it is given, also null, and asks nothing of it.
        if (callee is { Name: "AsEnumerable", TypeName: "System.Linq.Enumerable" })
        {
            Push(state, Pop(state, instruction));
            return true;
        }
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (types.Length == 0 || (isOfSpan ? callee.TypeArguments[0] : ElementOfQuery(types[0]) ?? (callee.Name == "Reverse" && types[0].Kind == CilTypeKind.Array ? types[0].Element : null)) is not { } element) return null;
        bool hasFunction = types.Length == 2 && types[1].Kind == CilTypeKind.Generic && types[1].Element!.Text == "System.Func`2";
        bool hasNumber = types.Length == 2 && types[1].Is(PrimitiveTypeCode.Int32) && callee.Name is "Take" or "Skip";
        if (types.Length > 2 || (types.Length == 2 && !hasFunction && !hasNumber)) throw Refuse($"the method {callee.Display}", instruction);
        CilType? gives = hasFunction ? types[1].Arguments[1] : null;
        bool asks = gives is not null && gives.Is(PrimitiveTypeCode.Boolean);

        char? step = callee.Name switch
        {
            "Where" when hasFunction => 'W',
            "Select" when hasFunction => 'S',
            "TakeWhile" when hasFunction => 't',
            "SkipWhile" when hasFunction => 'k',
            "Take" when hasNumber => 'T',
            "Skip" when hasNumber => 'K',
            "Distinct" when types.Length == 1 => 'D',
            "OrderBy" when hasFunction => 'O',
            "OrderByDescending" when hasFunction => 'o',
            "ThenBy" when hasFunction => 'P',
            "ThenByDescending" when hasFunction => 'p',
            "Order" when types.Length == 1 => 'O',
            "OrderDescending" when types.Length == 1 => 'o',
            "Reverse" when types.Length == 1 => 'R',
            _ => null,
        };
        PipelineEnd? wanted = callee.Name switch
        {
            "Sum" when IsNumber(callee.Signature.ReturnType) => PipelineEnd.Sum,
            "Max" when IsOrdered(callee.Signature.ReturnType) => PipelineEnd.Max,
            "Min" when IsOrdered(callee.Signature.ReturnType) => PipelineEnd.Min,
            "Average" when IsNumber(gives ?? element) => PipelineEnd.Average,
            "Count" => PipelineEnd.Count,
            "Any" => PipelineEnd.Any,
            "All" when asks => PipelineEnd.All,
            "First" => PipelineEnd.First,
            "FirstOrDefault" => PipelineEnd.FirstOrDefault,
            "Last" => PipelineEnd.Last,
            "LastOrDefault" => PipelineEnd.LastOrDefault,
            "Single" => PipelineEnd.Single,
            "SingleOrDefault" => PipelineEnd.SingleOrDefault,
            "ToArray" or "Concat" => PipelineEnd.ToArray,
            "ToList" => PipelineEnd.ToList,
            _ => null,
        };
        // Most methods fail with null, and not all. So this comes before the question for null.
        if (step is null && wanted is null) throw Refuse($"the method {callee.Display}", instruction);
        // A text is no list for LINQ, which reads one character after the other. All that LINQ does in another way for a list is refused with a lambda that could tell. So an array with the characters says the same. Nobody else ever sees it.
        ModelValue? text = !isOfSpan && state.Stack.Count >= types.Length ? OrNull(state.Stack[^types.Length]) : null;
        bool isText = text is not null && (IsCharacters(text) || IsAnyText(text));
        if (isText)
        {
            if (IsAnyText(text!)) throw Refuse("a text that is not known", instruction);
            bool isHere = place is not null;
            if (!Fails(_values.IsNull(text!), "System.ArgumentNullException", ref place)) return false;
            if (isHere && place is null) return true;
            if (!element.Is(PrimitiveTypeCode.Char)) throw Refuse("a value of another type than its place", instruction);
            Make(_values.Units(text!), new CilType(CilTypeKind.Array, element.Text + "[]") { Element = element }, instruction, state);
            state.Stack[^(types.Length + 1)] = Pop(state, instruction);
        }
        if (step is { } kind)
        {
            if (kind == 'D' && !IsUsual(element)) throw Refuse($"{callee.Display} of a type with an equality of its own", instruction);
            if (kind is 'O' or 'o' or 'P' or 'p')
            {
                CilType key = gives ?? element;
                // Which of two texts comes first is a matter of the language of the user.
                if (key.Is(PrimitiveTypeCode.String)) throw Refuse("an order of texts, which is another one for each culture", instruction);
                if (OrderOf(key) is null) throw Refuse($"{callee.Display} with a key that has an order of its own", instruction);
            }
            Push(state, _values.Pipeline(Longer(kind)));
            return true;
        }
        PipelineEnd end = wanted!.Value;
        bool isAboutNumbers = end is PipelineEnd.Sum or PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average;
        LinqPipeline whole = !hasFunction ? Popped() : Longer(isAboutNumbers ? 'S' : 'W');
        bool hasOrder = whole.Letters.IndexOfAny([.. LinqPipeline.OfAll]) >= 0;
        if (hasOrder)
        {
            // The result is the same in whatever order the lambdas are called, and .NET has many: one for each end, and for a program that was built to be small.
            if (HasEffectIn(whole)) throw Refuse($"{callee.Name} of a query with an order and a lambda that can fail or change something, which LINQ calls in an order of its own", instruction);
            if (place is null) return false;
            whole = WithoutOrder(whole, instruction, state, ref place);
        }
        if (whole.Steps.Count == 0)
        {
            ModelValue content = Read(state, whole.Source, instruction);
            switch (end)
            {
                case PipelineEnd.Count:
                    Push(state, _values.Length(content));
                    return true;
                case PipelineEnd.ToArray when isJoined:
                    PushJoined(content);
                    return true;
                // What was put in order is a new array already, which nobody else has, and so is that of a text.
                case PipelineEnd.ToArray or PipelineEnd.ToList when (hasOrder || isText) && !content.Type.Element!.IsReference && !content.Type.HasReferences:
                    NeedsNoRoom();
                    Make(content, callee.Signature.ReturnType, instruction, state);
                    return true;
                case PipelineEnd.Any:
                    Push(state, _values.FromBool(_values.Not(_values.Equal(_values.Length(content), _values.Literal(32, 0)))));
                    return true;
                case PipelineEnd.Sum when content.Type.Element!.IsBits && !hasOrder && !IsShort(content):
                case PipelineEnd.Average when element.Is(PrimitiveTypeCode.Int64) && !hasOrder && !IsShort(content):
                    // From some length on, .NET adds the numbers in several sums side by side, as many as the processor has room for, and each of them can overflow where one sum after the
                    // other would not.
                    throw Refuse("a sum of whole numbers that .NET adds in another order on each kind of processor (Sum(x => x) goes from the first to the last)", instruction);
            }
        }
        // LINQ can leave out a lambda, and its model is then nowhere called.
        foreach ((_, ModelValue? given) in whole.Steps)
            if (given is not null && IsFunction(given)) RequireRoom(_models(given.Function!), instruction);
        string steps = whole.Letters;
        if (LinqPipelines.MayLeaveOut(steps, end) && HasEffectIn(whole))
            throw Refuse($"{callee.Name} of a query with a lambda that can fail or change something, which LINQ does not always call", instruction);
        if (place is null) return false;

        if (!Walk(whole, end, isAboutNumbers, !hasOrder, instruction, state, ref place)) return false;
        if (isJoined && place is not null) PushJoined(Read(state, Pop(state, instruction), instruction));
        return true;

        // No step of a query gives more than it gets. So what comes out of a text is no longer than the text.
        void PushJoined(ModelValue characters)
        {
            if (!isText)
            {
                PushText(characters, state, instruction);
                return;
            }
            NeedsNoRoom();
            Push(state, _values.TextOf(characters));
        }

        LinqPipeline Longer(char kind)
        {
            ModelValue? given = types.Length == 2 ? Pop(state, instruction) : null;
            if (hasFunction && !IsFunction(given!)) throw Refuse("a delegate that is not known", instruction);
            LinqPipeline before = Popped();
            if (kind is 'P' or 'p' && before.Steps is not [.., ('O' or 'o' or 'P' or 'p', _)]) throw Refuse("another order after one that is not known", instruction);
            return before with
            {
                Steps = [.. before.Steps, (kind, given)],
                Types = kind == 'S' ? [.. before.Types, gives!] : before.Types,
                Keys = kind is 'O' or 'o' or 'P' or 'p' ? [.. before.Keys, gives ?? element] : before.Keys,
            };
        }

        LinqPipeline Popped()
        {
            ModelValue source = Pop(state, instruction);
            if (source.Pipeline is { } known) return known.Types[^1].SameAs(element) ? known : throw Refuse("a value of another type than its place", instruction);
            // With null there, Where and Select fail at once, and not when they are walked.
            ModelValue content = Read(state, source, instruction);
            CilType type = TypeAt(source, instruction);
            CilType? own = type.Kind == CilTypeKind.Array ? type.Element : CodeTypes.ElementOfList(type);
            if (own is null || !own.SameAs(element) || content.Type != ModelType.ArrayOf(TypeOf(element, instruction))) throw Refuse("a value of another type than its place", instruction);
            return new LinqPipeline(source, [], [element], []);
        }

        // Two of these with the same value are equal, and have the same hash code.
        static bool IsUsual(CilType type) => CodeTypes.Underlying(type) is { Kind: CilTypeKind.Primitive } known ? known.Primitive is (>= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.UInt64) or PrimitiveTypeCode.String : IsWideType(type);

        static bool IsOfSpan(CilMethod method) => method is { TypeName: "System.MemoryExtensions", Name: "Max" or "Min", TypeArguments.Count: 1 } && method.Assembly.Name == "System.Private.CoreLib" && method.Signature.ParameterTypes.Length == 1;

        // An array that was made here with a length that is written there.
        static bool IsShort(ModelValue array)
        {
            while (array.Operation == ModelOperation.SetElement) array = array.Arguments[0];
            return array.Operation switch
            {
                ModelOperation.NewArray => array.Arguments[0].IsLiteral && array.Arguments[0].Literal < ShortestInLanes,
                ModelOperation.Elements => array.Arguments.Count < ShortestInLanes,
                _ => array.Operation == ModelOperation.EmptyArray,
            };
        }

        // These have a Sum and an Average.
        static bool IsNumber(CilType type) => type.Is(PrimitiveTypeCode.Int32) || type.Is(PrimitiveTypeCode.Int64) || type.Is(PrimitiveTypeCode.Double) || IsDecimal(type);

        // What is the larger one of two numbers that are none, .NET decides in its own way. So `double` and `float` have no Max and no Min here.
        static bool IsOrdered(CilType type) => (type.Kind == CilTypeKind.Primitive && type.Primitive is >= PrimitiveTypeCode.Char and <= PrimitiveTypeCode.UInt64) || IsDecimal(type);

        static bool IsDecimal(CilType type) => type.Text == "System.Decimal" && IsCoreNamed(type);
    }
}
