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
        public static readonly Answer None = new(false, [], []), Null = new(true, [], []), Any = NotFollowed("an object that is not followed"), Outside = new(true, [], []) { IsOutside = true }, Choice = Outside with { IsChoice = true };

        /// <summary>Whether there are no other classes than these.</summary>
        public bool IsKnown => !IsOutside && Lost is null;

        /// <summary>Whether it can be an object that somebody brings of whom the code says nothing: what a method gets that others can call, or what an object gives that came in such a way.</summary>
        public bool IsOutside { get; init; }

        /// <summary>
        /// Whether somebody from outside can bring any object just there, as with a constructor that writes to the field what it is given. Then it does not matter which others the code makes for the same place. What a method got in some other call is no such
        /// choice: the methods of a field are followed for all objects together.
        /// </summary>
        public bool IsChoice { get; init; }

        /// <summary>Whether it hangs on what a method of .NET is given, of which only the calls in the program were looked at.</summary>
        public bool HangsOnCalls { get; init; }

        /// <summary>A place from which it can come and behind which nobody has looked. Null when there is none.</summary>
        public string? Lost { get; private init; }

        /// <summary>The methods that it calls when it is a delegate.</summary>
        public ImmutableArray<CilMethod> Codes { get; private init; } = [];

        /// <summary>What is left of it behind a cast.</summary>
        public Answer Below(CilType type) => Classes.All(c => MemoryTranslator.CanBe(c, type)) ? this : this with { Classes = [.. Classes.Where(c => MemoryTranslator.CanBe(c, type))] };

        /// <summary>Whether there were more classes than are counted. Then there are none here any more.</summary>
        private bool IsFull { get; init; }

        /// <summary>Whether code of .NET makes one of the objects that is of another type. What is in it that code has put there, and nobody has looked at that.</summary>
        public bool IsByNet { get; init; }

        /// <summary>Whether one of the objects is known only by the type behind which it stands, of which there are no other classes. Who has made it and what was put into it, nobody has looked at.</summary>
        public bool IsByType { get; private init; }

        /// <summary>The same where only the type says what it can be.</summary>
        /// <param name="all">All classes that there are behind the type.</param>
        /// <param name="isOfNet">Whether the type is one of .NET.</param>
        public Answer ByType(IReadOnlyList<CilType> all, bool isOfNet) => (this with { Lost = null, IsOutside = false, IsChoice = false, OrNull = true, IsByType = true, IsByNet = IsByNet || isOfNet, IsFull = false }).Or(None with { Classes = [.. all] }, MostOrigins);

        /// <summary>The same for an object of a type that somebody has chosen who is not known. They bring all objects of it.</summary>
        public Answer ByTheirs() => this with { Lost = null, IsOutside = true, IsChoice = true, IsFull = false };

        public static Answer Of(CilType type) => new(false, [type], []);

        public static Answer Calls(CilType type, CilMethod code) => new(false, [type], []) { Codes = [code] };

        public static Answer NotFollowed(string from) => new(true, [], []) { Lost = from };

        public Answer Or(Answer other, int most)
        {
            if (ReferenceEquals(other, None) || ReferenceEquals(this, other)) return this;
            ImmutableArray<CilType> classes = HasAll(Classes, other.Classes) ? Classes : Classes.Length == 0 ? other.Classes : Together(Classes, other.Classes);
            string? lost = Lost is null || (other.Lost is not null && string.CompareOrdinal(other.Lost, Lost) < 0) ? other.Lost ?? Lost : Lost;
            bool isFull = IsFull || other.IsFull || classes.Length > most;
            return new Answer(OrNull || other.OrNull, isFull ? [] : classes, [.. Arguments.Union(other.Arguments).Order()])
            {
                IsOutside = IsOutside || other.IsOutside, Lost = isFull ? lost ?? "more classes than are counted" : lost, IsFull = isFull,
                IsByNet = IsByNet || other.IsByNet, IsByType = IsByType || other.IsByType, IsChoice = IsChoice || other.IsChoice, HangsOnCalls = HangsOnCalls || other.HangsOnCalls,
                Codes = other.Codes.Length == 0 ? Codes : [.. Codes.Union(other.Codes).OrderBy(static c => c.Display, StringComparer.Ordinal)],
            };
        }

        /// <summary>The classes of two lists. All three are in the order of their texts.</summary>
        private static ImmutableArray<CilType> Together(ImmutableArray<CilType> a, ImmutableArray<CilType> b)
        {
            ImmutableArray<CilType>.Builder found = ImmutableArray.CreateBuilder<CilType>(a.Length + b.Length);
            for (int i = 0, j = 0; i < a.Length || j < b.Length;)
            {
                CilType next = j >= b.Length || (i < a.Length && string.CompareOrdinal(a[i].Text, b[j].Text) <= 0) ? a[i++] : b[j++];
                // Two libraries can have classes with one name.
                int before = found.Count - 1;
                while (before >= 0 && found[before].Text == next.Text && !CodeLibrary.ByHome.Equals(found[before], next)) before--;
                if (before < 0 || found[before].Text != next.Text) found.Add(next);
            }
            return found.DrainToImmutable();
        }

        /// <summary>Whether all of some classes are among others. Both are in the order of their texts.</summary>
        private static bool HasAll(ImmutableArray<CilType> all, ImmutableArray<CilType> some)
        {
            int at = 0;
            foreach (CilType one in some)
            {
                while (at < all.Length && !CodeLibrary.ByHome.Equals(all[at], one)) at++;
                if (at++ >= all.Length) return false;
            }
            return true;
        }

        public bool IsSame(Answer other)
            => IsOutside == other.IsOutside && IsByNet == other.IsByNet && IsByType == other.IsByType && IsChoice == other.IsChoice && HangsOnCalls == other.HangsOnCalls && Lost == other.Lost && OrNull == other.OrNull && Classes.SequenceEqual(other.Classes, CodeLibrary.ByHome) && Arguments.SequenceEqual(other.Arguments) && Codes.SequenceEqual(other.Codes);
    }

    /// <summary>A method, or else a field of a type with what stands for its type parameters.</summary>
    private sealed record Question(CilMethod? Method, CodeAssembly? Assembly, FieldDefinitionHandle Field, string Types)
    {
        /// <summary>What a method gives, before it is said which one.</summary>
        public static readonly Question OfResult = new(null, null, default, "");

        /// <summary>Where the call is when this is about the object on which a method calls another one. It is about what the method gives when this is null.</summary>
        public int? Call { get; init; }

        /// <summary>Which argument it is when this is about what the callers of a method hand over.</summary>
        public int? Argument { get; init; }

        /// <summary>With <see cref="Call"/>, which of the things that the call hands over this is about. It is about the object on which it is when this is null.</summary>
        public int? Given { get; init; }

        /// <summary>The argument when this is about what a method writes to the place that it is given there.</summary>
        public int? Writes { get; init; }

        /// <summary>Whether it is about the elements of an array that a method gives or that stands in a field, and not about the array.</summary>
        public bool IsElements { get; init; }

        /// <summary>Whether it is about an object that only code of the program has, or about a static method that it calls. Then it does not matter that others could call the same method on an object of their own.</summary>
        public bool IsHeld { get; init; }

        /// <summary>Whether it is about an argument of a method that the code which is followed has called itself. Then somebody from outside has not called it there.</summary>
        public bool IsReached { get; init; }

        /// <summary>Whether it is about what an argument brings into a static field, of which there is only one for all. Then it matters as well what the code of .NET hands over.</summary>
        public bool IsForAll { get; init; }

        /// <summary>The types themselves. Two questions with the same types have the same text for them, so they are not asked for here.</summary>
        public CilType[] Arguments { get; init; } = [];

        public bool Equals(Question? other) => other is not null && Equals(Method, other.Method) && Call == other.Call && Argument == other.Argument && Given == other.Given && Writes == other.Writes && IsElements == other.IsElements && IsHeld == other.IsHeld && IsForAll == other.IsForAll && IsReached == other.IsReached && Assembly == other.Assembly && Field == other.Field && Types == other.Types && Arguments.AsSpan().SequenceEqual(other.Arguments, CodeLibrary.ByHome);

        public override int GetHashCode() => HashCode.Combine(Method, Call, Argument, Given, (Writes, IsElements, IsHeld, IsForAll, IsReached), Field, Types);
    }

    /// <summary>
    /// Whether all ways are followed, also when one is found of which nothing can be said. The answer then has each class that the code shows, and whether the others come from outside or from where nobody has looked. That takes longer, so it is another
    /// object than the one which the models ask.
    /// </summary>
    private readonly bool _isForOrigins;
    private readonly Dictionary<Question, Answer> _known = [];
    private readonly Dictionary<(CodeAssembly, MethodDefinitionHandle), Shape?> _shapes = [];
    private readonly Dictionary<CodeAssembly, Mentions?> _mentions = [];

    /// <summary>For a method with its types, the methods and the fields that its code names, as far as they were looked for.</summary>
    private readonly Dictionary<CilMethod, (CilMethod?[] Called, (CodeAssembly, FieldDefinitionHandle, IReadOnlyList<CilType>)?[] Fields)> _tokens = [];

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

    /// <summary>Whether the code allows an object of a class at a call. Only who chooses for which classes to ask may use it: no instruction of .NET looks at the type of a reference to an interface.</summary>
    public bool CanBeAt(CilMethod method, int call, CilType type)
    {
        try
        {
            return ShapeIn(method) is not { } shape || Array.Find(shape.Calls, c => c.Offset == call) is not { Constrained: null, Given: [{ Length: > 0 } on, ..] } || new Follower(this, method, shape, static _ => Answer.Any) is var follower && Array.Exists(on, o => follower.CanBe(type, o, []));
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            return true;
        }
    }

    /// <summary>What a type alone says of an object behind it. Null when others can have classes there, or when they are too many.</summary>
    public Answer? ByType(CilType type)
    {
        if (!_byType.TryGetValue(type, out Answer? known)) _byType.Add(type, known = Closed(Answer.Any, type) is { Lost: null } answer ? answer : null);
        return known;
    }

    private readonly Dictionary<CilType, Answer?> _byType = new(CodeLibrary.ByHome);

    /// <summary>What an object behind a type can be that the code here declares: one of its own classes, or one that somebody else has written. Null when the own ones are too many to ask for each of them, or when it is no such type.</summary>
    public static Answer? ByProgram(CilType type)
        => ClassesBelow.InProgramBehind(type) is { Count: <= MostInProgram } all ? Answer.None.ByType(all, isOfNet: false) with { IsOutside = true } : null;

    private const int MostInProgram = 16;

    /// <summary>The classes of what stands in the elements of an array that is in a field.</summary>
    /// <param name="assembly">Where the field is.</param>
    /// <param name="field">The field.</param>
    /// <param name="types">What stands for the type parameters of its type.</param>
    /// <param name="isHeld">As for what stands in a field.</param>
    public Answer InElementsOf(CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types, bool isHeld = false) => Find(QuestionFor(assembly, field, types) with { IsElements = true, IsHeld = isHeld });

    private static Question QuestionFor(CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) => new(null, assembly, field, string.Join(", ", types.Select(static t => t.Text))) { Arguments = [.. types] };

    // ---- answers that hang on each other ---------------------------------------------------

    private Answer Find(Question first)
    {
        if (_known.TryGetValue(first, out Answer? known)) return known;
        var answers = new Dictionary<Question, Answer> { [first] = Answer.None };
        var askedBy = new Dictionary<Question, HashSet<Question>>();
        var open = new Queue<Question>([first]);
        var isOpen = new HashSet<Question> { first };
        while (open.TryDequeue(out Question? now))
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
        var follower = new Follower(this, method, shape, ask, asked.IsHeld, isReached: asked.Call is null);
        if (asked.IsElements) return follower.ElementsOf(shape.Returned, Uses.Returned);
        return follower.Of(asked switch
        {
            { Call: { } call } => Array.Find(shape.Calls, c => c.Offset == call) is { } site && (asked.Given ?? 0) is var at && at < site.Given.Length ? site.Given[at] : s_anywhere,
            { Writes: { } argument } => argument < shape.Through.Length ? shape.Through[argument] : s_anywhere,
            _ => shape.Returned,
        });
    }

    /// <summary>What the type of a place says of an object that is not followed. Nothing for a type behind which others can have classes.</summary>
    private Answer Closed(Answer answer, CilType? type)
    {
        if (!_isForOrigins || answer.IsKnown || type is null || type.IsPlace) return answer;
        if (type.Kind == CilTypeKind.AnyClass) return answer.ByTheirs();
        // What an array has as a list is in methods of this class, and the array is their object.
        if (IsOpen(type) || CodeTypes.IsStruct(type) || type.Text == "System.SZArrayHelper") return answer;
        // An array of a class below it has the same methods.
        IReadOnlyList<CilType>? all = type.Kind == CilTypeKind.Array || MemoryTranslator.IsSealed(type) ? [type] : ClassesBelow.AllBehind(type);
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
    /// <param name="isHeld">Whether only code of the program has the object on which the method is called.</param>
    /// <param name="isReached">Whether a call in the code that is followed has led to this method. Else anybody can have called it.</param>
    private sealed class Follower(ClassesGiven all, CilMethod method, Shape shape, Func<Question, Answer> ask, bool isHeld = false, bool isReached = false)
    {
        /// <summary>What the variables have, and after them the places and the elements, as far as it is known by now.</summary>
        private readonly Answer?[] _variables = new Answer?[shape.Variables.Length + shape.Behind.Length + shape.Arrays.Length];

        /// <summary>Those that this round has looked at.</summary>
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
                return found.IsKnown || !all._isForOrigins ? found : all.Closed(found, TypeOf(one));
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
                case From.Result: return Result(shape.Calls[one.Number], Question.OfResult);
                case From.Written: return Result(shape.Calls[shape.Lent[one.Number].Call], Question.OfResult with { Writes = shape.Lent[one.Number].Argument });
                case From.Behind: return Round(shape.Variables.Length + one.Number, () => OfAll(shape.Behind[one.Number]));
                case From.Element: return Round(shape.Variables.Length + shape.Behind.Length + one.Number, () => ElementsOf(shape.Arrays[one.Number]));
                case From.Field:
                {
                    (CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) = FieldAt(one.Number);
                    return InThat(shape.Fields[one.Number].On, QuestionFor(assembly, field, types));
                }
                case From.Variable: return Round(one.Number, () => OfAll(shape.Variables[one.Number]));
                default: return NotFollowed();
            }
        }

        /// <summary>What is in a variable, at a place or in an element, as far as it is known in this round. Each can hang on itself, as after <c>x = x.Next[0]</c> in a loop.</summary>
        private Answer Round(int number, Func<Answer> from)
        {
            Answer soFar = _variables[number] ?? Answer.None;
            if (!_seen.Add(number)) return soFar;
            Answer now = all.Both(soFar, from());
            if (now.IsSame(soFar)) return soFar;
            _hasChanged = true;
            return _variables[number] = now;
        }

        private Answer NotFollowed() => all._isForOrigins ? Answer.NotFollowed($"an object in {method.Display} that is not followed") : Answer.Any;

        private (CodeAssembly Assembly, FieldDefinitionHandle Field, IReadOnlyList<CilType> Types) FieldAt(int number)
        {
            if (Tokens.Fields[number] is { } known) return known;
            EntityHandle token = shape.Fields[number].Token;
            (CodeAssembly assembly, FieldDefinitionHandle field) = CodeTypes.FieldOf(method.Assembly, token);
            (CodeAssembly, FieldDefinitionHandle, IReadOnlyList<CilType>) found = (assembly, field, TypesOfOwner(method.Assembly, token, method.Context));
            Tokens.Fields[number] = found;
            return found;
        }

        /// <summary>The method that a call names.</summary>
        private CilMethod Called(Site site) => Tokens.Called[site.Number] ??= CilMethod.Resolve(method.Assembly, site.Method, method.Context);

        private (CilMethod?[] Called, (CodeAssembly, FieldDefinitionHandle, IReadOnlyList<CilType>)?[] Fields) Tokens
            => _tokens ??= all._tokens.TryGetValue(method, out var known) ? known : all._tokens[method] = (new CilMethod?[shape.Calls.Length], new (CodeAssembly, FieldDefinitionHandle, IReadOnlyList<CilType>)?[shape.Fields.Length]);

        private (CilMethod?[] Called, (CodeAssembly, FieldDefinitionHandle, IReadOnlyList<CilType>)?[] Fields)? _tokens;

        // ---- types --------------------------------------------------------------------------

        private CilType[] TypesOfVariables => field ??= [.. MemoryCode.ParametersOf(method).Select(static p => p.Type), .. MemoryCode.VariablesOf(method)];

        /// <summary>The type that the code has for what comes from somewhere, or null when it says none.</summary>
        private CilType? TypeOf(Origin one)
        {
            switch (one.Kind)
            {
                case From.Argument or From.Variable: return one.Number < TypesOfVariables.Length ? TypesOfVariables[one.Number] : null;
                case From.Result: return Called(shape.Calls[one.Number]).Signature.ReturnType;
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

        /// <summary>Whether an object of a class can come from somewhere, as far as the types there say it. An object that is cast has the type that it had before as well.</summary>
        public bool CanBe(CilType type, Origin one, HashSet<Origin> seen)
        {
            if (one.Kind == From.Null || !seen.Add(one)) return false;
            if (TypeOf(one) is { IsPlace: false } its && !MemoryTranslator.MayBeBelow(type, its)) return false;
            return one.Kind switch
            {
                From.Variable => shape.Variables[one.Number].Length == 0 || Array.Exists(shape.Variables[one.Number], o => CanBe(type, o, seen)),
                From.Made when shape.Made[one.Number] is { Operation: ILOpCode.Castclass or ILOpCode.Isinst, From: { Length: > 0 } from } => Array.Exists(from, o => CanBe(type, o, seen)),
                _ => true,
            };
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
                else if (one.Kind == From.Result && isOnlyHere) its = all.Both(Result(shape.Calls[one.Number], Question.OfResult with { IsElements = true }), WrittenTo(one));
                else if (one.Kind == From.Field)
                {
                    (CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) = FieldAt(one.Number);
                    its = InThat(shape.Fields[one.Number].On, QuestionFor(assembly, field, types) with { IsElements = true });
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
            From.Result => Called(shape.Calls[one.Number]) is { Name: "Empty", TypeName: "System.Array", Assembly.Name: "System.Private.CoreLib" },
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
                    return !IsOpen(ofNew) && made.From is [{ Kind: From.Code, Number: var code }] && Given(shape.Codes[code]) is { IsOpen: false } runs && !runs.Context.OfType.Concat(runs.TypeArguments).Any(IsOpen) ? Answer.Calls(ofNew, runs) : Answer.NotFollowed($"a {ofNew.Text} of a method that nobody knows");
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

        /// <summary>The method that a delegate gets. Of `T.Next` in C# the code names only the method of the interface.</summary>
        private CilMethod? Given((EntityHandle Method, EntityHandle? Constrained) code)
        {
            CilType? whose = code.Constrained is { } type ? CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, type, method.Context)) : null;
            return whose is not null && IsOpen(whose) ? null : CilMethod.ResolveForDelegate(whose, method.Assembly, code.Method, method.Context);
        }

        /// <summary>What a call gives, or what else is asked of the method that it runs.</summary>
        /// <param name="site">The call.</param>
        /// <param name="about">What is asked. It is for the method that the call runs.</param>
        private Answer Result(Site site, Question about)
        {
            CilMethod called = Called(site);
            if (!ReferenceEquals(about, Question.OfResult))
            {
                if (about.IsElements && called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Array", Name: "Empty" }) return Answer.None;
                return ResultOf(called, site, about);
            }
            // `Unsafe.As<T>(object)` gives what it is given.
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Runtime.CompilerServices.Unsafe", Name: "As", TypeArguments.Count: 1 }) return OfAll(site.Given[0]);
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Object", Name: "MemberwiseClone" }) return OfAll(site.Given[0]);
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Object", Name: "GetType" }) return Answer.Of(all.TypeOfTypes(called.Assembly));
            // For the handle of no type, as `default` is one, there is no object. `typeof` has the name of a type.
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Type", Name: "GetTypeFromHandle" }) return Answer.Of(all.TypeOfTypes(called.Assembly)) with { OrNull = !Array.TrueForAll(site.Given[0], static o => o.Kind == From.Token) };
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
            Answer on = all.WithArguments(OfAll(site.Given[0]), method, ask, isHeld, isReached: isReached);
            if (all.IsEnd(on)) return on;
            Answer found = (on.IsChoice ? Answer.Choice : on.IsOutside ? Answer.Outside : Answer.None) with { HangsOnCalls = on.HangsOnCalls };
            // An object of a class that only its own library has, nobody else can bring.
            if (on.IsOutside && !CodeTypes.IsOfCallers(MemoryCode.TypeOf(called))) found = Answer.NotFollowed($"the classes below {MemoryCode.TypeOf(called).Text}, which only its own library has");
            if (on.Lost is { } lost) found = all.Both(found, Answer.NotFollowed(lost));
            if (isOfDelegate && on.Classes.Length > 0) return on.Codes.Aggregate(found, (soFar, code) => all.Both(soFar, GivenByDelegate(code, site, about)));
            // Behind a cast there are only the classes that pass it. What an argument brings is known here for the first time.
            foreach (CilType one in on.Classes.Where(c => c.Kind == CilTypeKind.AnyClass || MemoryTranslator.MayBeBelow(c, MemoryCode.TypeOf(called))))
                found = all.Both(found, MemoryCode.AsSeenBy(called, one) is { } seen && MemoryCode.RunBy(seen, one) is { } runs ? Given(runs, site, about) : Answer.NotFollowed(called.Display));
            return found;
        }

        /// <summary>
        /// What is in an object, or what a method gives that is called on it. Who calls the methods of .NET is asked only in the program. So where .NET may have made the object itself, or where nobody knows who has made it, what comes from a caller can be from
        /// other code of .NET as well.
        /// </summary>
        private Answer InThat(Origin[] on, Question asked)
        {
            if (!all._isForOrigins) return ask(asked);
            (bool isHeld, bool mayBeByNet) = WhoHas(on);
            Answer found = ask(asked with { IsHeld = isHeld });
            if (!IsOfThis(on)) found = found with { IsChoice = false };
            return mayBeByNet && found is { IsOutside: true, Lost: null } ? found.Or(Answer.NotFollowed("what other code has put into an object that it has made"), all.Most) : found;
        }

        /// <summary>Whether something stands in the object of the method itself on all ways.</summary>
        private bool IsOfThis(Origin[] on) => IsThis(method, shape, on) || (on.Length > 0 && Array.TrueForAll(on, o => o.Kind == From.PlaceOfField && IsOfThis(shape.Fields[o.Number].On)));

        /// <summary>Whether only code of the program has an object, and whether code of .NET may have made it, other code than the one that has its class. Nothing is in a static field.</summary>
        private (bool IsHeld, bool MayBeByNet) WhoHas(Origin[] on)
        {
            if (on.Length == 0) return default;
            Answer found = Answer.None;
            bool areHeld = true;
            foreach (Origin one in on)
            {
                if (one.Kind == From.PlaceOfField)
                {
                    (bool isOne, bool mayBe) = WhoHas(shape.Fields[one.Number].On);
                    if (mayBe) return (false, true);
                    areHeld &= isOne;
                }
                else found = all.Both(found, Of(IsPlace(one) ? At(one) : one));
            }
            // Whoever asks what this method does has looked at its own object.
            if (!method.IsStatic && found.Arguments.Contains(0))
            {
                found = found with { Arguments = found.Arguments.Remove(0) };
                areHeld &= isHeld;
            }
            found = all.WithArguments(found, method, ask, isHeld, isReached: isReached);
            return found is { IsByNet: false, Lost: null } ? (areHeld && found is { IsOutside: false, IsByType: false }, false) : (false, true);
        }

        /// <summary>What a method gives for what this call hands over.</summary>
        private Answer Given(CilMethod runs, Site site, Question about)
        {
            Question asked = about with { Method = runs, Types = "" };
            // A method of .NET that the program calls here is not called by somebody else.
            bool isOfProgram = isHeld || (!method.Assembly.IsPartOfDotnet && runs.Assembly.IsPartOfDotnet);
            Answer given = all.Crossed(method, runs, runs.IsStatic || site.Operation == ILOpCode.Newobj ? ask(asked with { IsHeld = isOfProgram }) with { IsChoice = false } : InThat(site.Given[0], asked));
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
            Answer given = all.Crossed(method, code, ask(about with { Method = code, Types = "", Writes = about.Writes - shift }) with { IsChoice = false });
            if (all.IsEnd(given) || given.Arguments.Length == 0) return given;
            return given.Arguments.Aggregate(given with { Arguments = [] }, (found, one) => all.Both(found, one + shift is > 0 and var at && at < site.Given.Length ? OfAll(site.Given[at]) : Answer.NotFollowed($"the object of a delegate that calls {code.Display}")));
        }

        private static Answer Known(CilType type) => IsOpen(type) ? NotKnown(type) : Answer.Of(type);

        private static Answer NotKnown(CilType type) => Answer.NotFollowed($"an object of {type.Text}, where nobody knows the types");
    }

    /// <summary>What a method gives that another one calls. When code of .NET calls a part of .NET that is not its own, the calls in the program do not say all that is handed over, and it is as if that code had made the object.</summary>
    private Answer Crossed(CilMethod by, CilMethod runs, Answer given)
    {
        if (!_isForOrigins) return given;
        // The calls in the program are all looked at.
        if (!by.Assembly.IsPartOfDotnet) return given.HangsOnCalls ? given with { HangsOnCalls = false } : given;
        if (!runs.Assembly.IsPartOfDotnet || IsOneFamily(by, runs)) return given;
        if (given.Classes.Length > 0) given = given with { IsByNet = true };
        return given.Lost is null && (given.IsOutside || given.HangsOnCalls) ? given.Or(Answer.NotFollowed($"what {by.Display} hands over to {runs.Display}"), Most) : given;
    }

    private CilType? _typeOfTypes;

    /// <summary>The class of all objects of <c>Type</c> that .NET makes for types that exist.</summary>
    private CilType TypeOfTypes(CodeAssembly core)
        => _typeOfTypes ??= core.TryFindType("System.RuntimeType", out TypeDefinitionHandle type) ? CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, type, 0)) : throw new NotModeledException("the type System.RuntimeType");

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
        Answer found = who != Writers.Others || asked.IsHeld ? Answer.Null : Answer.Choice;
        bool isWritten = false, isStatic = (assembly.Metadata.GetFieldDefinition(asked.Field).Attributes & FieldAttributes.Static) != 0;
        IEnumerable<(CodeAssembly In, MethodDefinitionHandle Handle)> by = writers[asked.Field].Select(w => (assembly, w));
        if (who == Writers.Others)
        {
            foreach (CodeAssembly other in assembly.Library.Program)
            {
                if (other == assembly) continue;
                if (WritersOfOthersIn(other) is { } there) by = by.Concat(there[(assembly, asked.Field)].Select(w => (other, w)));
                else found = Both(found, Answer.NotFollowed("a field that more than one assembly can write to"));
            }
        }
        foreach ((CodeAssembly @in, MethodDefinitionHandle handle) in by)
        {
            var open = new CilMethod(@in, handle);
            if (ShapeIn(open) is not { } shape)
            {
                found = Both(found, Answer.NotFollowed(open.Display));
                if (IsEnd(found)) return found;
                continue;
            }
            foreach ((EntityHandle token, Origin[] on, Origin[] value) in shape.Stores)
            {
                try
                {
                    if (CodeTypes.FieldOf(@in, token) != (assembly, asked.Field)) continue;
                    if (ContextFor(open, token, asked.Arguments) is not { } context) continue;
                    isWritten |= Array.Exists(value, static v => v.Kind != From.Null);
                    var writer = new CilMethod(@in, handle, context);
                    // What a method is given and writes there comes from whoever calls it.
                    found = Both(found, WithArguments(new Follower(this, writer, shape, ask, asked.IsHeld && IsThis(writer, shape, on)).Of(value), writer, ask, asked.IsHeld, isStatic));
                }
                catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
                {
                    found = Both(found, Answer.NotFollowed(open.Display));
                }
                if (IsEnd(found)) return found;
            }
        }
        if (isOfRuntime && !isWritten) found = Answer.NotFollowed("a field that the runtime writes");
        return found.IsKnown ? found : Closed(found, TypeOf(asked));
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
                    if (FollowerFor(shape.Fields[i].Token, shape.Fields[i].On) is not var (writer, by)) continue;
                    var array = new Origin(From.Field, i);
                    if (!by.IsOnlyHere(array, Uses.None, (assembly, asked.Field))) return Both(found, Answer.NotFollowed($"{name}, which {open.Display} hands on"));
                    found = Both(found, WithArguments(by.WrittenTo(array), writer, ask, asked.IsHeld));
                }
                foreach ((EntityHandle token, Origin[] on, Origin[] value) in shape.Stores)
                    if (FollowerFor(token, on) is var (writer, by)) found = Both(found, WithArguments(by.ElementsOf(value, Uses.None, (assembly, asked.Field)), writer, ask, asked.IsHeld));
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                found = Both(found, Answer.NotFollowed(open.Display));
            }
            if (IsEnd(found)) return found;

            (CilMethod Writer, Follower By)? FollowerFor(EntityHandle token, Origin[] on)
            {
                if (CodeTypes.FieldOf(assembly, token) != (assembly, asked.Field) || ContextFor(open, token, asked.Arguments) is not { } context) return null;
                var writer = new CilMethod(assembly, handle, context);
                return (writer, new Follower(this, writer, shape, ask, asked.IsHeld && IsThis(writer, shape, on)));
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
    private Answer WithArguments(Answer answer, CilMethod method, Func<Question, Answer> ask, bool isHeld = false, bool isForAll = false, bool isReached = false)
    {
        if (answer.Arguments.Length == 0) return answer;
        if (!_isForOrigins) return Answer.Any;
        return answer.Arguments.Aggregate(answer with { Arguments = [] }, (all, one) => Both(all, Brought(one)));

        Answer Brought(int argument)
        {
            Answer found = ask(new Question(method, null, default, "") { Argument = argument, IsHeld = isHeld, IsForAll = isForAll, IsReached = isReached });
            return isReached ? found with { IsChoice = false } : found;
        }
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

    private readonly Dictionary<CodeAssembly, ILookup<(CodeAssembly, FieldDefinitionHandle), MethodDefinitionHandle>?> _writersOfOthers = [];

    /// <summary>The methods of an assembly that write to the fields of other ones, or take their places. Null when its code cannot be read.</summary>
    private ILookup<(CodeAssembly, FieldDefinitionHandle), MethodDefinitionHandle>? WritersOfOthersIn(CodeAssembly assembly)
    {
        if (_writersOfOthers.TryGetValue(assembly, out ILookup<(CodeAssembly, FieldDefinitionHandle), MethodDefinitionHandle>? known)) return known;
        var found = new HashSet<((CodeAssembly, FieldDefinitionHandle) Field, MethodDefinitionHandle By)>();
        try
        {
            foreach (MethodDefinitionHandle handle in assembly.Metadata.MethodDefinitions)
            {
                if (assembly.Metadata.GetMethodDefinition(handle).RelativeVirtualAddress is not (not 0 and var address)) continue;
                foreach (CilInstruction instruction in CilCode.Read(assembly.BodyAt(address).GetILReader(), ""))
                    if (instruction.Operation is ILOpCode.Stfld or ILOpCode.Stsfld or ILOpCode.Ldflda or ILOpCode.Ldsflda && CodeTypes.FieldOf(assembly, CilStack.TokenOf(instruction)) is var field && field.Assembly != assembly) found.Add((field, handle));
            }
            known = found.ToLookup(static f => f.Field, static f => f.By);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // The one that cannot be read may write to any of them.
        }
        _writersOfOthers.Add(assembly, known);
        return known;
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
