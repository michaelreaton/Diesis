// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Which classes the objects have that a method gives, those that stand in a field, and those on which a method is called. A method with <c>yield</c> gives an object of the one class that the compiler has made for it, and a field that only its own class writes has what this class
/// writes there. So whoever calls a virtual method on such an object knows which code runs.
/// </summary>
/// <remarks>
/// It is found from the code alone: each way on which an object can come to a <c>return</c> or into a field is followed back to where the object is made. One way that cannot be followed is enough, and nothing is said. Methods and fields can lead to
/// each other. So their answers are looked for together, beginning with "no class at all", until no one changes any more. The answers do not depend on which is asked for first.
/// </remarks>
internal sealed partial class ClassesGiven
{
    /// <summary>With more classes than this an answer says nothing.</summary>
    private const int MostClasses = 8;

    /// <summary>The same where it is asked for the origins.</summary>
    private const int MostOrigins = 200;

    /// <summary>How many methods and fields are followed for one answer.</summary>
    private const int MostAsked = 20_000;

    /// <summary>The classes that an object can have.</summary>
    /// <param name="OrNull">Whether there may be no object.</param>
    /// <param name="Classes">The classes, in the order of their texts.</param>
    /// <param name="Arguments">The arguments of the method that it can be as well, by their numbers, <c>this</c> first.</param>
    public sealed record Answer(bool OrNull, ImmutableArray<CilType> Classes, ImmutableArray<int> Arguments)
    {
        public static readonly Answer None = new(false, [], []), Null = new(true, [], []), Any = NotFollowed("an object that is not followed"), Outside = new(true, [], []) { IsOutside = true };

        /// <summary>Whether there are no other classes than these.</summary>
        public bool IsKnown => !IsOutside && Lost is null;

        /// <summary>Whether it can be an object that somebody brings of whom the code says nothing: what a method gets that others can call, or what an object gives that came in such a way.</summary>
        public bool IsOutside { get; private init; }

        /// <summary>A place from which it can come and behind which nobody has looked. Null when there is none.</summary>
        public string? Lost { get; private init; }

        /// <summary>The methods that it calls when it is a delegate.</summary>
        public ImmutableArray<CilMethod> Codes { get; private init; } = [];

        /// <summary>What is left of it behind a cast.</summary>
        public Answer Below(CilType type) => Classes.All(c => MemoryTranslator.MayBeBelow(c, type)) ? this : this with { Classes = [.. Classes.Where(c => MemoryTranslator.MayBeBelow(c, type))] };

        /// <summary>Whether there were more classes than are counted. Then there are none here any more.</summary>
        private bool IsFull { get; init; }

        /// <summary>Whether code of .NET makes one of the objects that is of another type. What is in it that code has put there, and nobody has looked at that.</summary>
        public bool IsByNet { get; init; }

        /// <summary>Whether one of the objects is known only by the type behind which it stands, of which there are no other classes. Who has made it and what was put into it, nobody has looked at.</summary>
        public bool IsByType { get; private init; }

        /// <summary>The same where only the type says what it can be.</summary>
        /// <param name="all">All classes that there are behind the type.</param>
        /// <param name="isOfNet">Whether the type is one of .NET.</param>
        public Answer ByType(IReadOnlyList<CilType> all, bool isOfNet) => (this with { Lost = null, OrNull = true, IsByType = true, IsByNet = IsByNet || isOfNet, IsFull = false }).Or(None with { Classes = [.. all] }, MostOrigins);

        /// <summary>The same for an object of a type that somebody has chosen who is not known. They bring all objects of it.</summary>
        public Answer ByTheirs() => this with { Lost = null, IsOutside = true, IsFull = false };

        public static Answer Of(CilType type) => new(false, [type], []);

        public static Answer Calls(CilType type, CilMethod code) => new(false, [type], []) { Codes = [code] };

        public static Answer NotFollowed(string from) => new(true, [], []) { Lost = from };

        public Answer Or(Answer other, int most)
        {
            if (ReferenceEquals(other, None) || ReferenceEquals(this, other)) return this;
            ImmutableArray<CilType> classes = other.Classes.Length == 0 ? Classes : Classes.Length == 0 ? other.Classes : [.. Classes.Concat(other.Classes).Distinct(CodeLibrary.ByHome).OrderBy(static t => t.Text, StringComparer.Ordinal)];
            string? lost = Lost is null || (other.Lost is not null && string.CompareOrdinal(other.Lost, Lost) < 0) ? other.Lost ?? Lost : Lost;
            bool isFull = IsFull || other.IsFull || classes.Length > most;
            return new Answer(OrNull || other.OrNull, isFull ? [] : classes, [.. Arguments.Union(other.Arguments).Order()])
            {
                IsOutside = IsOutside || other.IsOutside, Lost = isFull ? lost ?? "more classes than are counted" : lost, IsFull = isFull,
                IsByNet = IsByNet || other.IsByNet, IsByType = IsByType || other.IsByType,
                Codes = other.Codes.Length == 0 ? Codes : [.. Codes.Union(other.Codes).OrderBy(static c => c.Display, StringComparer.Ordinal)],
            };
        }

        public bool IsSame(Answer other)
            => IsOutside == other.IsOutside && IsByNet == other.IsByNet && IsByType == other.IsByType && Lost == other.Lost && OrNull == other.OrNull && Classes.SequenceEqual(other.Classes, CodeLibrary.ByHome) && Arguments.SequenceEqual(other.Arguments) && Codes.SequenceEqual(other.Codes);
    }

    /// <summary>A method, or else a field of a type with what stands for its type parameters.</summary>
    private readonly record struct Question(CilMethod? Method, CodeAssembly? Assembly, FieldDefinitionHandle Field, string Types)
    {
        /// <summary>Where the call is when this is about the object on which a method calls another one. It is about what the method gives when this is null.</summary>
        public int? Call { get; init; }

        /// <summary>Which argument it is when this is about what the callers of a method hand over.</summary>
        public int? Argument { get; init; }

        /// <summary>The argument when this is about what a method writes to the place that it is given there.</summary>
        public int? Writes { get; init; }

        /// <summary>Whether it is about the elements of an array that a method gives or that stands in a field, and not about the array.</summary>
        public bool IsElements { get; init; }

        /// <summary>Whether it is about an object that only code of the program has. Then it does not matter that others could call the same method on an object of their own.</summary>
        public bool IsHeld { get; init; }

        /// <summary>The types themselves. Two questions with the same types have the same text for them, so they are not asked for here.</summary>
        public CilType[] Arguments { get; init; } = [];

        public bool Equals(Question other) => Equals(Method, other.Method) && Call == other.Call && Argument == other.Argument && Writes == other.Writes && IsElements == other.IsElements && IsHeld == other.IsHeld && Assembly == other.Assembly && Field == other.Field && Types == other.Types && Arguments.AsSpan().SequenceEqual(other.Arguments, CodeLibrary.ByHome);

        public override int GetHashCode() => HashCode.Combine(Method, Call, Argument, (Writes, IsElements, IsHeld), Field, Types);
    }

    /// <summary>
    /// Whether all ways are followed, also when one is found of which nothing can be said. The answer then has each class that the code shows, and whether the others come from outside or from where nobody has looked. That takes longer, so it is another
    /// object than the one which the models ask.
    /// </summary>
    private readonly bool _isForOrigins;
    private readonly Dictionary<Question, Answer> _known = [];
    private readonly Dictionary<(CodeAssembly, MethodDefinitionHandle), Shape?> _shapes = [];
    private readonly Dictionary<CodeAssembly, Mentions?> _mentions = [];

    /// <param name="forOrigins">Whether to go on where a way cannot be followed, and to say why.</param>
    public ClassesGiven(bool forOrigins = false) => _isForOrigins = forOrigins;

    private int Most => _isForOrigins ? MostOrigins : MostClasses;

    /// <summary>Whether an answer stays what it is, whatever else is found.</summary>
    private bool IsEnd(Answer answer) => !_isForOrigins && !answer.IsKnown;

    /// <summary>What comes together from two ways.</summary>
    private Answer Both(Answer a, Answer b) => IsEnd(a) || IsEnd(b) ? Answer.Any : a.Or(b, Most) is var both && IsEnd(both) ? Answer.Any : both;

    /// <summary>The classes of what a call of this method gives. The call is not virtual any more, or the class of the object is known.</summary>
    public Answer GivenBy(CilMethod method) => Find(new Question(method, null, default, ""));

    /// <summary>The classes of the object on which a method calls another one.</summary>
    /// <param name="method">The method with the call.</param>
    /// <param name="call">Where the call is in its code.</param>
    public Answer On(CilMethod method, int call) => Find(new Question(method, null, default, "") { Call = call });

    /// <summary>The classes of what stands in a field.</summary>
    /// <param name="assembly">Where the field is.</param>
    /// <param name="field">The field.</param>
    /// <param name="types">What stands for the type parameters of its type.</param>
    /// <param name="isHeld">Whether it is the field of an object that only code of the program has, and that no method of .NET has made.</param>
    public Answer In(CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types, bool isHeld = false) => Find(QuestionFor(assembly, field, types) with { IsHeld = isHeld });

    /// <summary>What a type alone says of an object behind it. Null when others can have classes there, or when they are too many.</summary>
    public Answer? ByType(CilType type)
    {
        if (!_byType.TryGetValue(type, out Answer? known)) _byType.Add(type, known = Closed(Answer.Any, type) is { Lost: null } answer ? answer : null);
        return known;
    }

    private readonly Dictionary<CilType, Answer?> _byType = new(CodeLibrary.ByHome);

    /// <summary>The classes of what stands in the elements of an array that is in a field.</summary>
    /// <param name="assembly">Where the field is.</param>
    /// <param name="field">The field.</param>
    /// <param name="types">What stands for the type parameters of its type.</param>
    public Answer InElementsOf(CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) => Find(QuestionFor(assembly, field, types) with { IsElements = true });

    private static Question QuestionFor(CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) => new(null, assembly, field, string.Join(", ", types.Select(static t => t.Text))) { Arguments = [.. types] };

    // ---- answers that hang on each other ---------------------------------------------------

    private Answer Find(Question first)
    {
        if (_known.TryGetValue(first, out Answer? known)) return known;
        var answers = new Dictionary<Question, Answer> { [first] = Answer.None };
        var askedBy = new Dictionary<Question, HashSet<Question>>();
        var open = new Queue<Question>([first]);
        var isOpen = new HashSet<Question> { first };
        while (open.TryDequeue(out Question now))
        {
            isOpen.Remove(now);
            Answer found = Both(answers[now], now switch { { Argument: not null } => OfArgument(now, Ask), { Method: not null } => OfMethod(now, Ask), { IsElements: true } => OfElements(now, Ask), _ => OfField(now, Ask) });
            if (found.IsSame(answers[now])) continue;
            answers[now] = found;
            foreach (Question one in askedBy.GetValueOrDefault(now) ?? []) if (isOpen.Add(one)) open.Enqueue(one);

            Answer Ask(Question other)
            {
                if (_known.TryGetValue(other, out Answer? done)) return done;
                if (!askedBy.TryGetValue(other, out HashSet<Question>? by)) askedBy.Add(other, by = []);
                by.Add(now);
                if (answers.TryGetValue(other, out Answer? soFar)) return soFar;
                // Then nothing is said of the one that asks.
                if (answers.Count >= MostAsked) return Answer.NotFollowed("more methods than are followed");
                answers.Add(other, Answer.None);
                if (isOpen.Add(other)) open.Enqueue(other);
                return Answer.None;
            }
        }
        foreach ((Question one, Answer answer) in answers) _known.Add(one, answer);
        return answers[first];
    }

    private Answer OfMethod(Question asked, Func<Question, Answer> ask)
    {
        CilMethod method = asked.Method!;
        if (GrowingTypes.IsTooLong(method) || ShapeIn(method) is not { } shape) return Answer.NotFollowed(method.Display);
        var follower = new Follower(this, method, shape, ask);
        if (asked.IsElements) return follower.ElementsOf(shape.Returned, Uses.Returned);
        return follower.Of(asked switch
        {
            { Call: { } call } => Array.Find(shape.Calls, c => c.Offset == call) is { Given: [var on, ..] } ? on : s_anywhere,
            { Writes: { } argument } => argument < shape.Through.Length ? shape.Through[argument] : s_anywhere,
            _ => shape.Returned,
        });
    }

    /// <summary>What the type of a place says of an object that is not followed. Nothing for a type behind which others can have classes.</summary>
    private Answer Closed(Answer answer, CilType? type)
    {
        if (!_isForOrigins || answer.Lost is null || type is null || type.IsPlace) return answer;
        if (type.Kind == CilTypeKind.AnyClass) return answer.ByTheirs();
        if (IsOpen(type) || CodeTypes.IsStruct(type)) return answer;
        IReadOnlyList<CilType>? all = MemoryTranslator.IsSealed(type) ? [type] : ClassesBelow.AllBehind(type);
        return all is null || all.Count > MostClasses ? answer : answer.ByType(all, type.Kind != CilTypeKind.Array && type.Kind != CilTypeKind.Primitive && CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!).Assembly.IsPartOfDotnet);
    }

    /// <summary>The shape of a method, or null for one without code that could be followed.</summary>
    private Shape? ShapeIn(CilMethod method)
    {
        if (_shapes.TryGetValue((method.Assembly, method.Handle), out Shape? known)) return known;
        Shape? shape = null;
        try
        {
            if (MemoryCode.SaysWhatItDoes(method)) shape = ShapeOf(method.Assembly, method);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // Then nothing is known of it.
        }
        _shapes.Add((method.Assembly, method.Handle), shape);
        return shape;
    }

    /// <summary>Follows what goes through one method.</summary>
    /// <param name="all">What it is part of.</param>
    /// <param name="method">The method with its types.</param>
    /// <param name="shape">Its shape.</param>
    /// <param name="ask">Asks for the answer of another method or field, as far as it is known by now.</param>
    private sealed class Follower(ClassesGiven all, CilMethod method, Shape shape, Func<Question, Answer> ask)
    {
        /// <summary>What the variables have, as far as it is known by now.</summary>
        private readonly Answer?[] _variables = new Answer?[shape.Variables.Length];

        /// <summary>The variables that this round has looked at.</summary>
        private readonly HashSet<int> _seen = [];
        private bool _hasChanged;

        /// <summary>
        /// The classes of what comes from one of these places. What is in a variable can hang on the variable itself, as after <c>x = x.Next()</c> in a loop. So the variables begin with no class at all, and it goes round until
        /// no one gets another.
        /// </summary>
        public Answer Of(Origin[] origins)
        {
            while (true)
            {
                _hasChanged = false;
                _seen.Clear();
                Answer found = OfAll(origins);
                if (!_hasChanged) return found;
            }
        }

        private Answer OfAll(Origin[] origins)
        {
            Answer found = Answer.None;
            foreach (Origin one in origins)
            {
                found = all.Both(found, Of(one));
                if (all.IsEnd(found)) return found;
            }
            return found;
        }

        private Answer Of(Origin one)
        {
            try
            {
                Answer found = Found(one);
                return found.Lost is null || !all._isForOrigins ? found : all.Closed(found, TypeOf(one));
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                return Answer.NotFollowed(method.Display);
            }
        }

        private Answer Found(Origin one)
        {
            switch (one.Kind)
            {
                case From.Null: return Answer.Null;
                case From.Argument: return new Answer(false, [], [one.Number]);
                case From.Made: return Made(shape.Made[one.Number]);
                case From.Result: return Result(shape.Calls[one.Number], default);
                case From.Written: return Result(shape.Calls[shape.Lent[one.Number].Call], new Question { Writes = shape.Lent[one.Number].Argument });
                case From.Behind: return OfAll(shape.Behind[one.Number]);
                case From.Element: return ElementsOf(shape.Arrays[one.Number]);
                case From.Field:
                {
                    (CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) = FieldAt(one.Number);
                    return ask(QuestionFor(assembly, field, types));
                }
                case From.Variable:
                {
                    Answer soFar = _variables[one.Number] ?? Answer.None;
                    if (!_seen.Add(one.Number)) return soFar;
                    Answer now = all.Both(soFar, OfAll(shape.Variables[one.Number]));
                    if (now.IsSame(soFar)) return soFar;
                    _hasChanged = true;
                    return _variables[one.Number] = now;
                }
                default: return NotFollowed();
            }
        }

        private Answer NotFollowed() => all._isForOrigins ? Answer.NotFollowed($"an object in {method.Display} that is not followed") : Answer.Any;

        private (CodeAssembly Assembly, FieldDefinitionHandle Field, IReadOnlyList<CilType> Types) FieldAt(int number)
        {
            EntityHandle token = shape.Fields[number];
            (CodeAssembly assembly, FieldDefinitionHandle field) = CodeTypes.FieldOf(method.Assembly, token);
            return (assembly, field, TypesOfOwner(method.Assembly, token, method.Context));
        }

        // ---- types --------------------------------------------------------------------------

        private CilType[] TypesOfVariables => field ??= [.. MemoryCode.ParametersOf(method).Select(static p => p.Type), .. MemoryCode.VariablesOf(method)];

        /// <summary>The type that the code has for what comes from somewhere, or null when it says none.</summary>
        private CilType? TypeOf(Origin one)
        {
            switch (one.Kind)
            {
                case From.Argument or From.Variable: return one.Number < TypesOfVariables.Length ? TypesOfVariables[one.Number] : null;
                case From.Result: return CilMethod.Resolve(method.Assembly, shape.Calls[one.Number].Method, method.Context).Signature.ReturnType;
                case From.Field:
                {
                    (CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) = FieldAt(one.Number);
                    return assembly.Metadata.GetFieldDefinition(field).DecodeSignature(assembly.Types, new CilContext([.. types], []));
                }
                case From.Made when shape.Made[one.Number] is { Operation: ILOpCode.Newarr or ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Unbox_any, Type: { Kind: not HandleKind.MethodSpecification } named } made:
                {
                    CilType type = CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, named, method.Context));
                    return made.Operation == ILOpCode.Newarr ? method.Assembly.Types.GetSZArrayType(type) : type;
                }
                case From.Element:
                {
                    CilType?[] arrays = [.. shape.Ends(shape.Arrays[one.Number]).Where(static o => o.Kind != From.Null).Select(TypeOf)];
                    return arrays is [{ Kind: CilTypeKind.Array, Element: { } element }, ..] && arrays.All(a => a?.Text == arrays[0]!.Text) ? element : null;
                }
                default: return null;
            }
        }

        // ---- elements of arrays -------------------------------------------------------------

        /// <summary>The classes of what stands in the elements of some arrays.</summary>
        /// <param name="arrays">Where the arrays come from.</param>
        /// <param name="seen">What else may be done with them, as who asks has looked at it.</param>
        /// <param name="to">The field to which they may be written.</param>
        public Answer ElementsOf(Origin[] arrays, Uses seen = Uses.None, (CodeAssembly, FieldDefinitionHandle)? to = null)
        {
            Answer found = Answer.None;
            foreach (Origin one in shape.Ends(arrays))
            {
                if (one.Kind == From.Null || IsEmpty(one)) continue;
                Answer its = NotFollowed();
                bool isOnlyHere = IsOnlyHere(one, seen, to);
                if (one.Kind == From.Made && shape.Made[one.Number].Operation == ILOpCode.Newarr && isOnlyHere) its = all.Both(Answer.Null, WrittenTo(one));
                else if (one.Kind == From.Result && isOnlyHere) its = all.Both(Result(shape.Calls[one.Number], new Question { IsElements = true }), WrittenTo(one));
                else if (one.Kind == From.Field)
                {
                    (CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) = FieldAt(one.Number);
                    its = ask(QuestionFor(assembly, field, types) with { IsElements = true });
                }
                found = all.Both(found, TypeOf(one) is { Kind: CilTypeKind.Array, Element: { } element } ? all.Closed(its, element) : its);
                if (all.IsEnd(found)) return found;
            }
            return found;
        }

        /// <summary>Whether it is an array without an element. Whoever has it cannot write to it.</summary>
        public bool IsEmpty(Origin one) => one.Kind switch
        {
            From.Made => shape.Empty.Contains(one.Number),
            From.Result => CilMethod.Resolve(method.Assembly, shape.Calls[one.Number].Method, method.Context) is { Name: "Empty", TypeName: "System.Array", Assembly.Name: "System.Private.CoreLib" },
            _ => false,
        };

        /// <summary>What this method writes to the elements of what comes from somewhere.</summary>
        public Answer WrittenTo(Origin array) => shape.Elements.Where(e => shape.Ends(e.Array).Contains(array)).Aggregate(Answer.None, (found, one) => all.Both(found, OfAll(one.Value)));

        /// <summary>Whether nobody else gets what comes from somewhere.</summary>
        public bool IsOnlyHere(Origin one, Uses seen = Uses.None, (CodeAssembly, FieldDefinitionHandle)? to = null)
        {
            Uses its = shape.Used.GetValueOrDefault(one) & ~seen;
            if ((its & Uses.Stored) != 0 && to is not null && shape.Stores.Where(s => shape.Ends(s.Value).Contains(one)).All(s => CodeTypes.FieldOf(method.Assembly, s.Field) == to)) its &= ~Uses.Stored;
            return its == Uses.None;
        }

        // ---- what is made here, and what calls give ------------------------------------------

        private Answer Made((ILOpCode Operation, EntityHandle Type, Origin[] From) made)
        {
            CodeAssembly assembly = method.Assembly;
            switch (made.Operation)
            {
                case ILOpCode.Ldstr: return Answer.Of(assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String));
                case ILOpCode.Newobj:
                {
                    CilMethod constructor = CilMethod.Resolve(assembly, made.Type, method.Context);
                    CilType ofNew = MemoryCode.TypeOf(constructor);
                    if (!CodeTypes.IsDelegate(ofNew)) return Known(ofNew) is var one && assembly.IsPartOfDotnet && !IsOneFamily(constructor, method) ? one with { IsByNet = true } : one;
                    return !IsOpen(ofNew) && made.From is [{ Kind: From.Code, Number: var code }] && CilMethod.Resolve(assembly, shape.Codes[code], method.Context) is { IsOpen: false } runs && !runs.Context.OfType.Concat(runs.TypeArguments).Any(IsOpen) ? Answer.Calls(ofNew, runs) : Answer.NotFollowed($"a {ofNew.Text} of a method that nobody knows");
                }
            }
            if (made.Type.Kind == HandleKind.MethodSpecification) return Known(assembly.Types.GetSZArrayType(CilMethod.Resolve(assembly, made.Type, method.Context).TypeArguments[0]));
            CilType type = CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, made.Type, method.Context));
            if (made.Operation is ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Unbox_any) return IsOpen(type) ? OfAll(made.From) : OfAll(made.From).Below(type);
            if (made.Operation == ILOpCode.Newarr) return Known(assembly.Types.GetSZArrayType(type));
            if (IsOpen(type)) return type.Element is null && IsAlwaysClass(type) ? OfAll(made.From) : NotKnown(type);
            // Of a class it gives the object itself.
            if (!CodeTypes.IsStruct(type)) return OfAll(made.From);
            return type.Kind == CilTypeKind.Generic && type.Element!.Text == "System.Nullable`1" ? all.Both(Known(type.Arguments[0]), Answer.Null) : Known(type);
        }

        /// <summary>Whether only a class can stand for a type parameter for which nothing stands here.</summary>
        private bool IsAlwaysClass(CilType parameter)
        {
            CodeAssembly assembly = method.Assembly;
            (GenericParameter Parameter, bool IsOfType)[] all = [.. AnyClass.ParametersIn(method)];
            int index = Array.FindIndex(all, p => (p.IsOfType ? assembly.Types.GetGenericTypeParameter(CilContext.None, p.Parameter.Index) : assembly.Types.GetGenericMethodParameter(CilContext.None, p.Parameter.Index)).Text == parameter.Text);
            if (index < 0) return false;
            if ((all[index].Parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0) return true;
            foreach (GenericParameterConstraintHandle one in all[index].Parameter.GetConstraints())
            {
                CilType asked = CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, assembly.Metadata.GetGenericParameterConstraint(one).Type, method.Context));
                // The classes above structs are those of .NET that have no objects of their own.
                if (asked.Kind is CilTypeKind.Named or CilTypeKind.Generic && asked.Text is not ("System.ValueType" or "System.Enum" or "System.Object") && !CodeTypes.IsStruct(asked) && CilMethod.DefinitionOf(asked, assembly) is var (home, handle) && !CodeTypes.IsInterface(home, handle)) return true;
            }
            return false;
        }

        /// <summary>What a call gives, or what else is asked of the method that it runs.</summary>
        /// <param name="site">The call.</param>
        /// <param name="about">What is asked. It is for the method that the call runs.</param>
        private Answer Result(Site site, Question about)
        {
            CilMethod called = CilMethod.Resolve(method.Assembly, site.Method, method.Context);
            if (about != default)
            {
                if (about.IsElements && called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Array", Name: "Empty" }) return Answer.None;
                return ResultOf(called, site, about);
            }
            // `Unsafe.As<T>(object)` gives what it is given.
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Runtime.CompilerServices.Unsafe", Name: "As", TypeArguments.Count: 1 }) return OfAll(site.Given[0]);
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Object", Name: "MemberwiseClone" }) return OfAll(site.Given[0]);
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Object", Name: "GetType" } or { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Type", Name: "GetTypeFromHandle" }) return Answer.Of(all.TypeOfTypes(called.Assembly));
            // What was written to a text or a file is given back from there, and who has written it nobody knows.
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Runtime.Serialization.SerializationInfo", Name: "GetValue" or "GetValueNoThrow" }) return Answer.Outside;
            if (called is { Assembly.Name: "System.Private.CoreLib", Name: "get_Default", Context.OfType: [var compared] } && !IsOpen(compared) && called.Assembly.NameOf(called.DeclaringType) is "System.Collections.Generic.EqualityComparer`1" or "System.Collections.Generic.Comparer`1")
                return MemoryCode.UsualComparersOf(compared, called.Assembly, called.Assembly.NameOf(called.DeclaringType) == "System.Collections.Generic.Comparer`1").Aggregate(Answer.None, (found, one) => all.Both(found, Answer.Of(one.Class)));
            return ResultOf(called, site, about);
        }

        private Answer ResultOf(CilMethod called, Site site, Question about)
        {
            CilType? type = site.Constrained is { } constrained ? CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, constrained, method.Context)) : null;
            if (type is not null && CodeTypes.IsStruct(type))
            {
                // What a struct has from `object` works on a copy of it in a box.
                return CilMethod.InsteadOf(called, type) is { } own ? Given(own, site, about) : Answer.NotFollowed(called.Display);
            }
            // Whoever chooses the type that stands for a type parameter chooses this as well.
            bool isOfAny = type is { Kind: CilTypeKind.AnyClass } || (type is not null && IsOpen(type));
            // A static method of an interface is called on the type that stands for a type parameter, and this can have another one than the interface.
            if (called.IsStatic && (type is not null || called.IsVirtual)) return isOfAny ? Answer.Outside : Answer.NotFollowed(called.Display);
            if (called is { Name: "CreateInstance", TypeName: "System.Activator", TypeArguments: [var wanted], Signature.ParameterTypes.Length: 0 }) return wanted.Kind == CilTypeKind.AnyClass || IsOpen(wanted) ? Answer.Outside : Known(wanted);
            bool isOfDelegate = called.Name == "Invoke" && CodeTypes.IsDelegate(called.Assembly, called.DeclaringType);
            if (!isOfDelegate && (site.Operation != ILOpCode.Callvirt || !called.IsOverridable)) return called.IsAbstract ? Answer.NotFollowed(called.Display) : Given(called, site, about);
            if (type is not null) return isOfAny ? Answer.Outside : Answer.NotFollowed(called.Display);
            Answer on = all.WithArguments(OfAll(site.Given[0]), method, ask);
            if (all.IsEnd(on)) return on;
            Answer found = on.IsOutside ? Answer.Outside : Answer.None;
            if (on.Lost is { } lost) found = all.Both(found, Answer.NotFollowed(lost));
            if (isOfDelegate && on.Classes.Length > 0) return on.Codes.Aggregate(found, (soFar, code) => all.Both(soFar, GivenByDelegate(code, site, about)));
            foreach (CilType one in on.Classes)
                found = all.Both(found, MemoryCode.AsSeenBy(called, one) is { } seen && MemoryCode.RunBy(seen, one) is { } runs ? Given(runs, site, about) : Answer.NotFollowed(called.Display));
            return found;
        }

        /// <summary>What a method gives for what this call hands over.</summary>
        private Answer Given(CilMethod runs, Site site, Question about)
        {
            Answer given = ask(about with { Method = runs, Types = "" });
            if (all.IsEnd(given) || given.Arguments.Length == 0) return given;
            Answer found = given with { Arguments = [] };
            // A constructor has the new object before the others.
            int shift = site.Operation == ILOpCode.Newobj ? 1 : 0;
            foreach (int argument in given.Arguments) found = all.Both(found, argument - shift is >= 0 and var at && at < site.Given.Length ? OfAll(site.Given[at]) : Answer.Any);
            return found;
        }

        /// <summary>What a delegate gives that calls a method.</summary>
        private Answer GivenByDelegate(CilMethod code, Site site, Question about)
        {
            // The method begins with the object that the delegate has, or with what it is given.
            int shift = site.Given.Length - MemoryCode.ParametersOf(code).Count();
            Answer given = ask(about with { Method = code, Types = "", Writes = about.Writes - shift });
            if (all.IsEnd(given) || given.Arguments.Length == 0) return given;
            return given.Arguments.Aggregate(given with { Arguments = [] }, (found, one) => all.Both(found, one + shift is > 0 and var at && at < site.Given.Length ? OfAll(site.Given[at]) : Answer.NotFollowed($"the object of a delegate that calls {code.Display}")));
        }

        private static Answer Known(CilType type) => IsOpen(type) ? NotKnown(type) : Answer.Of(type);

        private static Answer NotKnown(CilType type) => Answer.NotFollowed($"an object of {type.Text}, where nobody knows the types");
    }

    private CilType? _typeOfTypes;

    /// <summary>The class of all objects of <c>Type</c> that .NET makes for types that exist.</summary>
    private CilType TypeOfTypes(CodeAssembly core)
        => _typeOfTypes ??= core.TryFindType("System.RuntimeType", out TypeDefinitionHandle type) ? CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, type, (byte)SignatureTypeKind.Class)) : throw new NotModeledException("the type System.RuntimeType");

    private static bool IsOpen(CilType type) => (type.Kind == CilTypeKind.Other && type.Text.StartsWith('!')) || (type.Element is { } element && IsOpen(element)) || type.Arguments.Any(IsOpen);

    /// <summary>What stands for the type parameters of the type that a token names with a field.</summary>
    private static IReadOnlyList<CilType> TypesOfOwner(CodeAssembly from, EntityHandle token, CilContext context)
        => token.Kind == HandleKind.FieldDefinition ? OwnTypes(from, (FieldDefinitionHandle)token, context)
            : CodeTypes.AsInSignature(CilMethod.TypeAt(from, from.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent, context)).Arguments;

    // A token of the field itself stands only in code where nobody has to say the types. In a generic type the compiler never writes one.
    private static IReadOnlyList<CilType> OwnTypes(CodeAssembly from, FieldDefinitionHandle field, CilContext context)
        => from.Metadata.GetTypeDefinition(from.Metadata.GetFieldDefinition(field).GetDeclaringType()).GetGenericParameters().Count is var count && count <= context.OfType.Count ? [.. context.OfType.Take(count)] : throw new NotModeledException("a field of a generic type without its type arguments");

    // ---- fields ----------------------------------------------------------------------------

    private Answer OfField(Question asked, Func<Question, Answer> ask)
    {
        CodeAssembly assembly = asked.Assembly!;
        Writers who = WhoWrites(assembly, asked.Field);
        // The runtime itself writes to fields of this one, and no code says to which.
        bool isOfRuntime = assembly.Name == "System.Private.CoreLib";
        if (!_isForOrigins && (who != Writers.Here || isOfRuntime)) return Answer.Any;
        if (who == Writers.Anybody || MentionsIn(assembly)?.Writers is not { } writers) return assembly.IsMissing ? Answer.NotFollowed("a field that is written without its name") : Closed(Answer.NotFollowed("a field that is written without its name"), TypeOf(asked));
        // Until somebody writes there, it is null.
        Answer found = who != Writers.Others ? Answer.Null : !asked.IsHeld ? Answer.Outside : assembly.Library.Program.Any(a => a != assembly) ? Answer.NotFollowed("a field that more than one assembly can write to") : Answer.Null;
        bool isWritten = false;
        foreach (MethodDefinitionHandle handle in writers[asked.Field])
        {
            var open = new CilMethod(assembly, handle);
            if (ShapeIn(open) is not { } shape)
            {
                found = Both(found, Answer.NotFollowed(open.Display));
                if (IsEnd(found)) return found;
                continue;
            }
            foreach ((EntityHandle token, Origin[] value) in shape.Stores)
            {
                try
                {
                    if (CodeTypes.FieldOf(assembly, token) != (assembly, asked.Field)) continue;
                    if (ContextFor(open, token, asked.Arguments) is not { } context) continue;
                    isWritten |= Array.Exists(value, static v => v.Kind != From.Null);
                    var writer = new CilMethod(assembly, handle, context);
                    // What a method is given and writes there comes from whoever calls it.
                    found = Both(found, WithArguments(new Follower(this, writer, shape, ask).Of(value), writer, ask, asked.IsHeld));
                }
                catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
                {
                    found = Both(found, Answer.NotFollowed(open.Display));
                }
                if (IsEnd(found)) return found;
            }
        }
        if (isOfRuntime && !isWritten) found = Answer.NotFollowed("a field that the runtime writes");
        return found.Lost is null ? found : Closed(found, TypeOf(asked));
    }

    /// <summary>The type of a field, for the types that stand for the type parameters of its class.</summary>
    private static CilType TypeOf(Question asked) => asked.Assembly!.Metadata.GetFieldDefinition(asked.Field).DecodeSignature(asked.Assembly.Types, new CilContext(asked.Arguments, []));

    /// <summary>What stands in the elements of an array in a field that only its own assembly sees. All methods there that name the field are looked at: what they write to elements, and whether one of them gives the array away.</summary>
    private Answer OfElements(Question asked, Func<Question, Answer> ask)
    {
        CodeAssembly assembly = asked.Assembly!;
        if (_isForOrigins && IsAlwaysEmpty(assembly, asked.Field)) return Answer.Null;
        string name = $"an array in {assembly.NameOf(assembly.Metadata.GetFieldDefinition(asked.Field).GetDeclaringType())}.{assembly.Metadata.GetString(assembly.Metadata.GetFieldDefinition(asked.Field).Name)}";
        if (WhoWrites(assembly, asked.Field) != Writers.Here || !IsHidden(assembly, asked.Field) || (assembly.Name == "System.Private.CoreLib" && !_isForOrigins) || MentionsIn(assembly) is not { } mentions) return Answer.NotFollowed(name);
        Answer found = Answer.None;
        foreach (MethodDefinitionHandle handle in mentions.By[asked.Field])
        {
            var open = new CilMethod(assembly, handle);
            if (ShapeIn(open) is not { } shape) return Both(found, Answer.NotFollowed(open.Display));
            try
            {
                for (int i = 0; i < shape.Fields.Length; i++)
                {
                    if (FollowerFor(shape.Fields[i]) is not var (writer, by)) continue;
                    var array = new Origin(From.Field, i);
                    if (!by.IsOnlyHere(array, Uses.None, (assembly, asked.Field))) return Both(found, Answer.NotFollowed($"{name}, which {open.Display} hands on"));
                    found = Both(found, WithArguments(by.WrittenTo(array), writer, ask));
                }
                foreach ((EntityHandle token, Origin[] value) in shape.Stores)
                    if (FollowerFor(token) is var (writer, by)) found = Both(found, WithArguments(by.ElementsOf(value, Uses.None, (assembly, asked.Field)), writer, ask));
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                found = Both(found, Answer.NotFollowed(open.Display));
            }
            if (IsEnd(found)) return found;

            (CilMethod Writer, Follower By)? FollowerFor(EntityHandle token)
            {
                if (CodeTypes.FieldOf(assembly, token) != (assembly, asked.Field) || ContextFor(open, token, asked.Arguments) is not { } context) return null;
                var writer = new CilMethod(assembly, handle, context);
                return (writer, new Follower(this, writer, shape, ask));
            }
        }
        return found;
    }

    /// <summary>Whether a field that is <c>readonly</c> has an array without an element in every object, as the one with which each new list begins. Then it does not matter who else has it.</summary>
    private bool IsAlwaysEmpty(CodeAssembly assembly, FieldDefinitionHandle field)
    {
        if (_alwaysEmpty.TryGetValue((assembly, field), out bool known)) return known;
        known = (assembly.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.InitOnly) != 0 && WhoWrites(assembly, field) == Writers.Here && MentionsIn(assembly) is { } mentions && mentions.Writers[field].Any() && mentions.Writers[field].All(IsIt);
        _alwaysEmpty.Add((assembly, field), known);
        return known;

        bool IsIt(MethodDefinitionHandle handle)
        {
            var writer = new CilMethod(assembly, handle);
            if (ShapeIn(writer) is not { } shape) return false;
            // Whoever has the place of the field could write another array there.
            if (CilCode.Read(assembly.BodyAt(writer.Address).GetILReader(), writer.Display).Exists(i => i.Operation is ILOpCode.Ldflda or ILOpCode.Ldsflda && CodeTypes.FieldOf(assembly, CilStack.TokenOf(i)) == (assembly, field))) return false;
            var by = new Follower(this, writer, shape, static _ => Answer.Any);
            return shape.Stores.Where(s => CodeTypes.FieldOf(assembly, s.Field) == (assembly, field)).All(s => shape.Ends(s.Value) is { Length: > 0 } all && all.All(by.IsEmpty));
        }
    }

    private readonly Dictionary<(CodeAssembly Assembly, FieldDefinitionHandle Field), bool> _alwaysEmpty = [];

    // ---- arguments -------------------------------------------------------------------------

    /// <summary>An answer with what stands for the arguments of the method. Where only classes are asked for, anybody can call it.</summary>
    private Answer WithArguments(Answer answer, CilMethod method, Func<Question, Answer> ask, bool isHeld = false)
    {
        if (answer.Arguments.Length == 0) return answer;
        if (!_isForOrigins) return Answer.Any;
        return answer.Arguments.Aggregate(answer with { Arguments = [] }, (all, one) => Both(all, ask(new Question(method, null, default, "") { Argument = one, IsHeld = isHeld })));
    }

    // ---- who writes to a field --------------------------------------------------------------

    /// <summary>What stands for the type parameters of a method when it writes to the field of a type with some types. Null when it writes to the field of another one.</summary>
    private static CilContext? ContextFor(CilMethod open, EntityHandle token, CilType[] types) => Solved(open, c => TypesOfOwner(open.Assembly, token, c), types);

    private enum Writers
    {
        /// <summary>Only its own assembly. A field that is <c>readonly</c> is written only by the constructors of its type.</summary>
        Here,

        /// <summary>Any code that has the object.</summary>
        Others,

        /// <summary>Somebody who does not name it.</summary>
        Anybody,
    }

    private Writers WhoWrites(CodeAssembly assembly, FieldDefinitionHandle handle)
    {
        // What a library does to its fields whose file is not there, nobody sees.
        if (assembly.IsMissing) return Writers.Anybody;
        MetadataReader metadata = assembly.Metadata;
        FieldDefinition field = metadata.GetFieldDefinition(handle);
        TypeDefinition type = metadata.GetTypeDefinition(field.GetDeclaringType());
        CilType content = field.DecodeSignature(assembly.Types, CilContext.None);
        bool isClass = content.Kind is CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Array || content.Is(PrimitiveTypeCode.Object);
        // With a layout of its own two fields can be one place.
        if (!(isClass || (_isForOrigins && content.Kind == CilTypeKind.Other)) || CodeTypes.IsStruct(content) || (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout) return Writers.Anybody;
        // The field of such a struct stands for several, and these are written without its name.
        if (assembly.HasAttribute(type.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute")) return Writers.Anybody;
        // What reads objects from a text or a file goes by such marks, and writes to private fields as well.
        if (!assembly.IsPartOfDotnet && (((type.Attributes & OwnFields.Serializable) != 0 && (field.Attributes & FieldAttributes.Static) == 0) || OwnFields.TellsOthers(assembly, type.GetCustomAttributes()) || OwnFields.TellsOthers(assembly, field.GetCustomAttributes()))) return Writers.Others;
        return (field.Attributes & FieldAttributes.InitOnly) != 0 || IsHidden(assembly, handle) ? Writers.Here : Writers.Others;
    }

    /// <summary>Whether no other assembly sees a field.</summary>
    private static bool IsHidden(CodeAssembly assembly, FieldDefinitionHandle handle)
    {
        MetadataReader metadata = assembly.Metadata;
        FieldDefinition field = metadata.GetFieldDefinition(handle);
        bool hasFriends = CodeTypes.HasFriends(assembly);
        if ((field.Attributes & FieldAttributes.FieldAccessMask) is var access && Is(access is FieldAttributes.Private, access is FieldAttributes.Assembly or FieldAttributes.FamANDAssem)) return true;
        for (TypeDefinition around = metadata.GetTypeDefinition(field.GetDeclaringType()); ; around = metadata.GetTypeDefinition(around.GetDeclaringType()))
        {
            TypeAttributes visible = around.Attributes & TypeAttributes.VisibilityMask;
            if (Is(visible is TypeAttributes.NestedPrivate, visible is TypeAttributes.NotPublic or TypeAttributes.NestedAssembly or TypeAttributes.NestedFamANDAssem)) return true;
            if (around.GetDeclaringType().IsNil) return false;
        }

        bool Is(bool isPrivate, bool isInternal) => isPrivate || (isInternal && !hasFriends);
    }

    /// <summary>The field of an assembly that an instruction of it names. Null for a field of another one, and for a type or a method.</summary>
    private static FieldDefinitionHandle? FieldNamedBy(CodeAssembly assembly, CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        return token.Kind == HandleKind.FieldDefinition || (token.Kind == HandleKind.MemberReference && assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field)
            ? CodeTypes.OwnFieldOf(assembly, token) : null;
    }

    /// <summary>The methods of an assembly that name its fields.</summary>
    /// <param name="Writers">For each field those that write to it, or take its place.</param>
    /// <param name="By">For each field these and those that read it.</param>
    private sealed record Mentions(ILookup<FieldDefinitionHandle, MethodDefinitionHandle> Writers, ILookup<FieldDefinitionHandle, MethodDefinitionHandle> By);

    /// <summary>Who names the fields of an assembly. Null when the code of a method cannot be read.</summary>
    private Mentions? MentionsIn(CodeAssembly assembly)
    {
        if (_mentions.TryGetValue(assembly, out Mentions? known)) return known;
        var readers = new HashSet<(FieldDefinitionHandle Field, MethodDefinitionHandle Method)>();
        var found = new HashSet<(FieldDefinitionHandle Field, MethodDefinitionHandle Method)>();
        try
        {
            foreach (MethodDefinitionHandle handle in assembly.Metadata.MethodDefinitions)
            {
                MethodDefinition method = assembly.Metadata.GetMethodDefinition(handle);
                // Such a method gives a reference to a private field.
                if (method.RelativeVirtualAddress == 0 && assembly.HasAttribute(method.GetCustomAttributes(), "System.Runtime.CompilerServices.UnsafeAccessorAttribute") && !(_isForOrigins && assembly.IsPartOfDotnet)) throw new NotModeledException("a method that reaches private fields");
                if (method.RelativeVirtualAddress == 0) continue;
                if ((method.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.Unmanaged)) != 0) throw new NotModeledException("a method without code of its own");
                foreach (CilInstruction instruction in CilCode.Read(assembly.BodyAt(method.RelativeVirtualAddress).GetILReader(), ""))
                {
                    bool isRead = instruction.Operation is ILOpCode.Ldfld or ILOpCode.Ldsfld;
                    if (isRead || instruction.Operation is ILOpCode.Stfld or ILOpCode.Stsfld or ILOpCode.Ldflda or ILOpCode.Ldsflda or ILOpCode.Ldtoken && FieldNamedBy(assembly, instruction) is not null)
                        if (FieldNamedBy(assembly, instruction) is { } field) (isRead ? readers : found).Add((field, handle));
                }
            }
            known = new Mentions(found.ToLookup(static f => f.Field, static f => f.Method), found.Union(readers).ToLookup(static f => f.Field, static f => f.Method));
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // The one that cannot be read may write to any of them.
        }
        _mentions.Add(assembly, known);
        return known;
    }
}
