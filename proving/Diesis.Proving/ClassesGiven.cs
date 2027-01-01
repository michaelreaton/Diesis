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

    /// <summary>How many methods and fields are followed for one answer.</summary>
    private const int MostAsked = 20_000;

    /// <summary>The classes that an object can have.</summary>
    /// <param name="IsKnown">Whether there are no others.</param>
    /// <param name="OrNull">Whether there may be no object.</param>
    /// <param name="Classes">The classes, in the order of their texts.</param>
    /// <param name="Arguments">The arguments of the method that it can be as well, by their numbers, <c>this</c> first.</param>
    public sealed record Answer(bool IsKnown, bool OrNull, ImmutableArray<CilType> Classes, ImmutableArray<int> Arguments)
    {
        public static readonly Answer None = new(true, false, [], []), Null = new(true, true, [], []), Any = new(false, true, [], []);

        public static Answer Of(CilType type) => new(true, false, [type], []);

        public Answer Or(Answer other)
        {
            if (!IsKnown || !other.IsKnown) return Any;
            ImmutableArray<CilType> classes = other.Classes.Length == 0 ? Classes : Classes.Length == 0 ? other.Classes : [.. Classes.Concat(other.Classes).Distinct(CodeLibrary.ByHome).OrderBy(static t => t.Text, StringComparer.Ordinal)];
            return classes.Length > MostClasses ? Any : new Answer(true, OrNull || other.OrNull, classes, [.. Arguments.Union(other.Arguments).Order()]);
        }

        public bool IsSame(Answer other) => IsKnown == other.IsKnown && OrNull == other.OrNull && Classes.SequenceEqual(other.Classes, CodeLibrary.ByHome) && Arguments.SequenceEqual(other.Arguments);
    }

    /// <summary>A method, or else a field of a type with what stands for its type parameters.</summary>
    private readonly record struct Question(CilMethod? Method, CodeAssembly? Assembly, FieldDefinitionHandle Field, string Types)
    {
        /// <summary>Where the call is when this is about the object on which a method calls another one. It is about what the method gives when this is null.</summary>
        public int? Call { get; init; }

        /// <summary>The types themselves. Two questions with the same types have the same text for them, so they are not asked for here.</summary>
        public CilType[] Arguments { get; init; } = [];

        public bool Equals(Question other) => Equals(Method, other.Method) && Call == other.Call && Assembly == other.Assembly && Field == other.Field && Types == other.Types && Arguments.AsSpan().SequenceEqual(other.Arguments, CodeLibrary.ByHome);

        public override int GetHashCode() => HashCode.Combine(Method, Call, Field, Types);
    }

    private readonly Dictionary<Question, Answer> _known = [];
    private readonly Dictionary<(CodeAssembly, MethodDefinitionHandle), Shape?> _shapes = [];
    private readonly Dictionary<CodeAssembly, ILookup<FieldDefinitionHandle, MethodDefinitionHandle>?> _writers = [];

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
    public Answer In(CodeAssembly assembly, FieldDefinitionHandle field, IReadOnlyList<CilType> types) => Find(QuestionFor(assembly, field, types));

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
            Answer found = answers[now].Or(now.Method is { } method ? OfMethod(method, now.Call, Ask) : OfField(now, Ask));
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
                if (answers.Count >= MostAsked) return Answer.Any;
                answers.Add(other, Answer.None);
                if (isOpen.Add(other)) open.Enqueue(other);
                return Answer.None;
            }
        }
        foreach ((Question one, Answer answer) in answers) _known.Add(one, answer);
        return answers[first];
    }

    private Answer OfMethod(CilMethod method, int? call, Func<Question, Answer> ask)
    {
        if (GrowingTypes.IsTooLong(method) || ShapeIn(method) is not { } shape) return Answer.Any;
        Origin[] asked = call is null ? shape.Returned : Array.Find(shape.Calls, c => c.Offset == call) is { Given: [var on, ..] } ? on : s_anywhere;
        return new Follower(method, shape, ask).Of(asked);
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
    /// <param name="method">The method with its types.</param>
    /// <param name="shape">Its shape.</param>
    /// <param name="ask">Asks for the answer of another method or field, as far as it is known by now.</param>
    private sealed class Follower(CilMethod method, Shape shape, Func<Question, Answer> ask)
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
                found = found.Or(Of(one));
                if (!found.IsKnown) return Answer.Any;
            }
            return found;
        }

        private Answer Of(Origin one)
        {
            try
            {
                switch (one.Kind)
                {
                    case From.Null: return Answer.Null;
                    case From.Argument: return new Answer(true, false, [], [one.Number]);
                    case From.Made: return Made(shape.Made[one.Number]);
                    case From.Result: return Result(shape.Calls[one.Number]);
                    case From.Field:
                    {
                        EntityHandle token = shape.Fields[one.Number];
                        (CodeAssembly assembly, FieldDefinitionHandle field) = CodeTypes.FieldOf(method.Assembly, token);
                        return ask(QuestionFor(assembly, field, TypesOfOwner(method.Assembly, token, method.Context)));
                    }
                    case From.Variable:
                    {
                        Answer soFar = _variables[one.Number] ?? Answer.None;
                        if (!_seen.Add(one.Number)) return soFar;
                        Answer now = soFar.Or(OfAll(shape.Variables[one.Number]));
                        if (now.IsSame(soFar)) return soFar;
                        _hasChanged = true;
                        return _variables[one.Number] = now;
                    }
                    default: return Answer.Any;
                }
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                return Answer.Any;
            }
        }

        private Answer Made((ILOpCode Operation, EntityHandle Type, Origin[] From) made)
        {
            CodeAssembly assembly = method.Assembly;
            switch (made.Operation)
            {
                case ILOpCode.Ldstr: return Answer.Of(assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String));
                case ILOpCode.Newobj: return Known(MemoryCode.TypeOf(CilMethod.Resolve(assembly, made.Type, method.Context)));
            }
            CilType type = CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, made.Type, method.Context));
            if (made.Operation == ILOpCode.Newarr) return Known(assembly.Types.GetSZArrayType(type));
            if (IsOpen(type)) return Answer.Any;
            // Of a class it gives the object itself.
            if (!CodeTypes.IsStruct(type)) return OfAll(made.From);
            return type.Kind == CilTypeKind.Generic && type.Element!.Text == "System.Nullable`1" ? Known(type.Arguments[0]).Or(Answer.Null) : Known(type);
        }

        private Answer Result(Site site)
        {
            CilMethod called = CilMethod.Resolve(method.Assembly, site.Method, method.Context);
            // `Unsafe.As<T>(object)` gives what it is given.
            if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Runtime.CompilerServices.Unsafe", Name: "As", TypeArguments.Count: 1 }) return OfAll(site.Given[0]);
            CilType? type = site.Constrained is { } constrained ? CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, constrained, method.Context)) : null;
            if (type is not null && CodeTypes.IsStruct(type))
            {
                // What a struct has from `object` works on a copy of it in a box.
                return CilMethod.InsteadOf(called, type) is { } own ? Given(own, site) : Answer.Any;
            }
            // A static method of an interface is called on the type that stands for a type parameter, and this can have another one than the interface.
            if (called.IsStatic && (type is not null || called.IsVirtual)) return Answer.Any;
            if (site.Operation != ILOpCode.Callvirt || !called.IsOverridable) return called.IsAbstract ? Answer.Any : Given(called, site);
            if (type is not null) return Answer.Any;
            Answer on = OfAll(site.Given[0]);
            if (!on.IsKnown || on.Arguments.Length > 0) return Answer.Any;
            Answer found = Answer.None;
            foreach (CilType one in on.Classes)
                found = found.Or(MemoryCode.AsSeenBy(called, one) is { } seen && MemoryCode.RunBy(seen, one) is { } runs ? Given(runs, site) : Answer.Any);
            return found;
        }

        /// <summary>What a method gives for what this call hands over.</summary>
        private Answer Given(CilMethod runs, Site site)
        {
            Answer given = ask(new Question(runs, null, default, ""));
            if (!given.IsKnown || given.Arguments.Length == 0) return given;
            Answer found = given with { Arguments = [] };
            foreach (int argument in given.Arguments) found = argument < site.Given.Length ? found.Or(OfAll(site.Given[argument])) : Answer.Any;
            return found;
        }

        private static Answer Known(CilType type) => IsOpen(type) ? Answer.Any : Answer.Of(type);
    }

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
        if (!IsWrittenOnlyHere(assembly, asked.Field) || WritersIn(assembly) is not { } writers) return Answer.Any;
        // Until somebody writes there, it is null.
        Answer found = Answer.Null;
        foreach (MethodDefinitionHandle handle in writers[asked.Field])
        {
            var open = new CilMethod(assembly, handle);
            if (ShapeIn(open) is not { } shape) return Answer.Any;
            foreach ((EntityHandle token, Origin[] value) in shape.Stores)
            {
                try
                {
                    if (CodeTypes.FieldOf(assembly, token) != (assembly, asked.Field)) continue;
                    if (ContextFor(open, token, asked.Arguments) is not { } context) continue;
                    found = found.Or(new Follower(new CilMethod(assembly, handle, context), shape, ask).Of(value));
                }
                catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
                {
                    return Answer.Any;
                }
                // What a method is given and writes there comes from anybody who calls it.
                if (!found.IsKnown || found.Arguments.Length > 0) return Answer.Any;
            }
        }
        return found;
    }

    /// <summary>What stands for the type parameters of a method when it writes to the field of a type with some types. Null when it writes to the field of another one.</summary>
    private static CilContext? ContextFor(CilMethod open, EntityHandle token, CilType[] types)
    {
        CodeAssembly assembly = open.Assembly;
        int ofType = assembly.Metadata.GetTypeDefinition(open.DeclaringType).GetGenericParameters().Count, ofMethod = assembly.Metadata.GetMethodDefinition(open.Handle).GetGenericParameters().Count;
        CilType[] typeParameters = [.. Enumerable.Range(0, ofType).Select(i => assembly.Types.GetGenericTypeParameter(CilContext.None, i))];
        CilType[] methodParameters = [.. Enumerable.Range(0, ofMethod).Select(i => assembly.Types.GetGenericMethodParameter(CilContext.None, i))];
        IReadOnlyList<CilType> named = TypesOfOwner(assembly, token, new CilContext(typeParameters, methodParameters));
        if (named.Count != types.Length) throw new NotModeledException("a field of a type with another number of types");
        for (int i = 0; i < types.Length; i++)
        {
            CilType one = named[i];
            int asType = Array.FindIndex(typeParameters, p => p.Text == one.Text), asMethod = Array.FindIndex(methodParameters, p => p.Text == one.Text);
            if (asType >= 0) typeParameters[asType] = types[i];
            else if (asMethod >= 0) methodParameters[asMethod] = types[i];
            // `Box<int>` and `Box<string>` have a field each. With an open type on one of the sides they can be one.
            else if (!IsOpen(one) && !AnyClass.IsIn(types[i]) && !AnyClass.IsIn(one) && !CodeLibrary.IsOne(one, types[i])) return null;
        }
        return new CilContext(typeParameters, methodParameters);
    }

    /// <summary>Whether no other assembly can write to a field. One that is <c>readonly</c> is written only by the constructors of its type.</summary>
    private static bool IsWrittenOnlyHere(CodeAssembly assembly, FieldDefinitionHandle handle)
    {
        MetadataReader metadata = assembly.Metadata;
        FieldDefinition field = metadata.GetFieldDefinition(handle);
        TypeDefinition type = metadata.GetTypeDefinition(field.GetDeclaringType());
        CilType content = field.DecodeSignature(assembly.Types, CilContext.None);
        // With a layout of its own two fields can be one place.
        if (!(content.Kind is CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Array || content.Is(PrimitiveTypeCode.Object)) || CodeTypes.IsStruct(content) || (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout) return false;
        // The field of such a struct stands for several, and these are written without its name.
        if (assembly.HasAttribute(type.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute")) return false;
        // The runtime itself writes to fields here, and no code says to which.
        if (assembly.Name == "System.Private.CoreLib") return false;
        // What reads objects from a text or a file goes by such marks, and writes to private fields as well.
        if (!assembly.IsPartOfDotnet && ((type.Attributes & OwnFields.Serializable) != 0 || OwnFields.TellsOthers(assembly, type.GetCustomAttributes()) || OwnFields.TellsOthers(assembly, field.GetCustomAttributes()))) return false;
        if ((field.Attributes & FieldAttributes.InitOnly) != 0) return true;
        bool hasFriends = CodeTypes.HasFriends(assembly);
        if ((field.Attributes & FieldAttributes.FieldAccessMask) is var access && IsHidden(access is FieldAttributes.Private, access is FieldAttributes.Assembly or FieldAttributes.FamANDAssem)) return true;
        for (TypeDefinition around = type; ; around = metadata.GetTypeDefinition(around.GetDeclaringType()))
        {
            TypeAttributes visible = around.Attributes & TypeAttributes.VisibilityMask;
            if (IsHidden(visible is TypeAttributes.NestedPrivate, visible is TypeAttributes.NotPublic or TypeAttributes.NestedAssembly or TypeAttributes.NestedFamANDAssem)) return true;
            if (around.GetDeclaringType().IsNil) return false;
        }

        bool IsHidden(bool isPrivate, bool isInternal) => isPrivate || (isInternal && !hasFriends);
    }

    /// <summary>The field of an assembly that an instruction of it names. Null for a field of another one, and for a type or a method.</summary>
    private static FieldDefinitionHandle? FieldNamedBy(CodeAssembly assembly, CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        return token.Kind == HandleKind.FieldDefinition || (token.Kind == HandleKind.MemberReference && assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field)
            ? CodeTypes.OwnFieldOf(assembly, token) : null;
    }

    /// <summary>For each field the methods of its assembly that write to it, or take its place. Null when the code of one cannot be read.</summary>
    private ILookup<FieldDefinitionHandle, MethodDefinitionHandle>? WritersIn(CodeAssembly assembly)
    {
        if (_writers.TryGetValue(assembly, out ILookup<FieldDefinitionHandle, MethodDefinitionHandle>? known)) return known;
        var found = new HashSet<(FieldDefinitionHandle Field, MethodDefinitionHandle Method)>();
        try
        {
            foreach (MethodDefinitionHandle handle in assembly.Metadata.MethodDefinitions)
            {
                MethodDefinition method = assembly.Metadata.GetMethodDefinition(handle);
                // Such a method gives a reference to a private field.
                if (method.RelativeVirtualAddress == 0 && assembly.HasAttribute(method.GetCustomAttributes(), "System.Runtime.CompilerServices.UnsafeAccessorAttribute")) throw new NotModeledException("a method that reaches private fields");
                if (method.RelativeVirtualAddress == 0) continue;
                if ((method.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.Unmanaged)) != 0) throw new NotModeledException("a method without code of its own");
                foreach (CilInstruction instruction in CilCode.Read(assembly.BodyAt(method.RelativeVirtualAddress).GetILReader(), ""))
                    if (instruction.Operation is ILOpCode.Stfld or ILOpCode.Stsfld or ILOpCode.Ldflda or ILOpCode.Ldsflda or ILOpCode.Ldtoken && FieldNamedBy(assembly, instruction) is { } field) found.Add((field, handle));
            }
            known = found.ToLookup(static f => f.Field, static f => f.Method);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // The one that cannot be read may write to any of them.
        }
        _writers.Add(assembly, known);
        return known;
    }
}
