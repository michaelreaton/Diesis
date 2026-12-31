// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>A LINQ pipeline that nothing has walked yet.</summary>
/// <param name="Source">The place of the array or list that it begins with. What is there counts when it is walked, and not when it is made.</param>
/// <param name="Steps">What each <c>Where</c> and <c>Select</c> was given.</param>
/// <param name="Types">The type of the elements of the source, and then what each <c>Select</c> gives.</param>
internal sealed record LinqPipeline(ModelValue Source, IReadOnlyList<(char Kind, ModelValue Function)> Steps, IReadOnlyList<CilType> Types)
{
    /// <summary>The places that it refers to: that of the source, and those of the objects of its delegates.</summary>
    public IEnumerable<ModelPlace> Places => Steps.Select(static s => s.Function.Arguments.Count == 0 ? null : s.Function.Arguments[0].Place).Prepend(Source.Place).OfType<ModelPlace>();
}

/// <remarks>
/// <c>Where</c> and <c>Select</c> do nothing until something asks for the elements, and then each element goes through all steps before the next one is read. So a pipeline is a value
/// here that remembers where it begins and what its steps are, and a method that ends it is a call of the method that <see cref="LinqPipelines"/> writes for such a pipeline.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>The shortest array of numbers that .NET may add in several sums at once: four times the shortest vector.</summary>
    private const int ShortestInLanes = 16;

    /// <summary>A pipeline with other places for its source and for the objects of its delegates.</summary>
    private ModelValue WithPlaces(LinqPipeline pipeline, System.Func<ModelValue?, ModelValue?> place)
        => _values.Pipeline(pipeline with { Source = place(pipeline.Source)!, Steps = [.. pipeline.Steps.Select(s => (s.Kind, On(s.Function, place(ObjectOf(s.Function)))))] });

    /// <summary>A call of a method of LINQ over an array, a list or a pipeline. Null when it is of anything else.</summary>
    private bool? CallOfLinq(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        // From .NET 11 on, the compiler takes the methods for spans for these two questions about an array, and makes the array a span for them.
        if (IsSpanOfArray(callee) && _blocks.After(instruction.Offset).FirstOrDefault() is { Operation: ILOpCode.Call } next && IsOfSpan(Resolve(next))) return true;
        bool isOfSpan = IsOfSpan(callee);
        if (!isOfSpan && (callee.TypeName != "System.Linq.Enumerable" || callee.Assembly.Name != "System.Linq")) return null;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (types.Length == 0 || (isOfSpan ? callee.TypeArguments[0] : CodeTypes.ElementOfList(types[0])) is not { } element) return null;
        bool hasFunction = types.Length == 2 && types[1].Kind == CilTypeKind.Generic && types[1].Element!.Text == "System.Func`2";
        if (types.Length > 2 || (types.Length == 2 && !hasFunction)) throw Refuse($"the method {callee.Display}", instruction);
        CilType? gives = hasFunction ? types[1].Arguments[1] : null;
        bool asks = gives is not null && gives.Is(PrimitiveTypeCode.Boolean);

        if (callee.Name is "Where" or "Select" && hasFunction)
        {
            LinqPipeline longer = Longer(callee.Name == "Where" ? 'W' : 'S');
            Push(state, _values.Pipeline(longer));
            return true;
        }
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
            "ToArray" => PipelineEnd.ToArray,
            "ToList" => PipelineEnd.ToList,
            _ => null,
        };
        if (wanted is not { } end) throw Refuse($"the method {callee.Display}", instruction);

        bool isAboutNumbers = end is PipelineEnd.Sum or PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average;
        LinqPipeline whole = !hasFunction ? Popped() : Longer(isAboutNumbers ? 'S' : 'W');
        if (whole.Steps.Count == 0)
        {
            ModelValue content = Read(state, whole.Source, instruction);
            switch (end)
            {
                case PipelineEnd.Count:
                    Push(state, _values.Length(content));
                    return true;
                case PipelineEnd.Any:
                    Push(state, _values.FromBool(_values.Not(_values.Equal(_values.Length(content), _values.Literal(32, 0)))));
                    return true;
                case PipelineEnd.Sum when content.Type.Element!.IsBits && !IsShort(content):
                case PipelineEnd.Average when element.Is(PrimitiveTypeCode.Int64) && !IsShort(content):
                    // From some length on, .NET adds the numbers in several sums side by side, as many as the processor has room for, and each of them can overflow where one sum after the
                    // other would not.
                    throw Refuse("a sum of whole numbers that .NET adds in another order on each kind of processor (Sum(x => x) goes from the first to the last)", instruction);
            }
        }
        // .NET does not call the step at all then, or it does, by how the program was built.
        if (end == PipelineEnd.Any && whole.Steps.All(static s => s.Kind == 'S')) throw Refuse("the question whether a Select gives anything", instruction);
        if (place is null) return false;

        CilType last = whole.Types[^1];
        var shape = new PipelineShape(string.Concat(whole.Steps.Select(static s => s.Kind)), end, isAboutNumbers && last.Kind == CilTypeKind.Primitive ? last.Primitive : null, isAboutNumbers && last.Kind != CilTypeKind.Primitive);
        CilMethod walk = _assembly.Library.PipelineOf(shape, [.. whole.Types.Take(shape.TypeParameters)]);
        Push(state, whole.Source);
        foreach ((_, ModelValue function) in whole.Steps) Push(state, function);
        return Call(walk, false, instruction, state, ref place);

        LinqPipeline Longer(char kind)
        {
            ModelValue function = Pop(state, instruction);
            if (!IsFunction(function)) throw Refuse("a delegate that is not known", instruction);
            LinqPipeline before = Popped();
            return before with { Steps = [.. before.Steps, (kind, function)], Types = kind == 'S' ? [.. before.Types, gives!] : before.Types };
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
            return new LinqPipeline(source, [], [element]);
        }

        static bool IsSpanOfArray(CilMethod method) => method.Name == "op_Implicit" && method.TypeName.StartsWith("System.ReadOnlySpan<", System.StringComparison.Ordinal) && method.Assembly.Name == "System.Private.CoreLib" && method.Signature.ParameterTypes is [{ Kind: CilTypeKind.Array }];

        static bool IsOfSpan(CilMethod method) => method is { TypeName: "System.MemoryExtensions", Name: "Max" or "Min", TypeArguments.Count: 1 } && method.Assembly.Name == "System.Private.CoreLib" && method.Signature.ParameterTypes.Length == 1;

        // An array that was made here with a length that is written there.
        static bool IsShort(ModelValue array)
        {
            while (array.Operation == ModelOperation.SetElement) array = array.Arguments[0];
            return array.Operation == ModelOperation.NewArray && array.Arguments[0].IsLiteral && array.Arguments[0].Literal < ShortestInLanes;
        }

        static bool IsNumber(CilType type) => IsOrdered(type) || type.Is(PrimitiveTypeCode.Double);

        // What is the larger one of two numbers that are none, .NET decides in its own way.
        static bool IsOrdered(CilType type) => type.Is(PrimitiveTypeCode.Int32) || type.Is(PrimitiveTypeCode.Int64) || (type.Text == "System.Decimal" && IsCoreNamed(type));
    }
}
