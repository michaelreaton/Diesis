// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Proving;

/// <summary>What a LINQ pipeline ends with.</summary>
internal enum PipelineEnd
{
    Sum,
    Count,
    Any,
    All,
    Max,
    Min,
    Average,
    First,
    FirstOrDefault,
    Last,
    LastOrDefault,
    Single,
    SingleOrDefault,
    ToArray,
    ToList,
}

/// <summary>A LINQ pipeline without its delegates: which steps it has, and how it ends. Two with the same shape are walked by one method.</summary>
/// <param name="Steps">
/// One letter for each step: <c>W</c> for <c>Where</c>, <c>S</c> for <c>Select</c>, <c>T</c> for <c>Take</c>, <c>K</c> for <c>Skip</c>, <c>t</c> for <c>TakeWhile</c>, <c>k</c> for <c>SkipWhile</c> and <c>D</c> for
/// <c>Distinct</c>. They stand in the order of <see cref="LinqPipelines.OrderOf"/>.
/// </param>
/// <param name="End">How it ends. The last step of <see cref="PipelineEnd.All"/> is the question that it asks.</param>
/// <param name="Number">The type of the numbers that are added or compared, where the end does that. All other types are type parameters.</param>
/// <param name="IsDecimal">Whether these numbers are <c>decimal</c>, which is no primitive type.</param>
/// <param name="KeepsPlace">Whether <c>Last</c> or <c>Single</c> remembers where the element stands and not the element. A model does not say of an object in a variable which one of several it is.</param>
/// <param name="IsNoList">Whether the source is neither an array nor a list for .NET, as with a query that was put in order. Only <c>Average</c> without a step has another way for these.</param>
/// <param name="AsksSelect">Whether <c>Any</c> calls the lambda of a <c>Select</c>, although what it gives says nothing. .NET does that or not, and a lambda that could tell has been refused.</param>
internal sealed record PipelineShape(string Steps, PipelineEnd End, PrimitiveTypeCode? Number, bool IsDecimal, bool KeepsPlace = false, bool IsNoList = false, bool AsksSelect = false)
{
    /// <summary>Whether the method does not call the lambda of a <c>Select</c>, since the number of elements answers the question.</summary>
    public bool LeavesOutSelect => !AsksSelect && End == PipelineEnd.Any && KeepsAll && Steps.Contains('S');

    private string NumberName => IsDecimal ? "_decimal" : Number switch
    {
        PrimitiveTypeCode.Int32 => "_int",
        PrimitiveTypeCode.Int64 => "_long",
        PrimitiveTypeCode.Double => "_double",
        PrimitiveTypeCode.UInt32 => "_uint",
        PrimitiveTypeCode.UInt64 => "_ulong",
        PrimitiveTypeCode.SByte => "_sbyte",
        PrimitiveTypeCode.Byte => "_byte",
        PrimitiveTypeCode.Int16 => "_short",
        PrimitiveTypeCode.UInt16 => "_ushort",
        PrimitiveTypeCode.Char => "_char",
        null => "",
        _ => throw new InvalidOperationException("No end of a query is about numbers of this type."),
    };

    /// <summary>Whether the first of two numbers with equal bits on top is the larger one. Types that are shorter than 32 bits are compared as <c>int</c>, which has room for them.</summary>
    public bool IsUnsigned => Number is PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.UInt64;

    public bool HasNumber => IsDecimal || Number is not null;

    /// <summary>The name of the method that walks it.</summary>
    public string Name => string.Concat((End == PipelineEnd.All ? Steps[..^1] : Steps).Select(static s => s switch { 'W' => "Where_", 'S' => "Select_", 'T' => "Take_", 'K' => "Skip_", 't' => "TakeWhile_", 'k' => "SkipWhile_", _ => "Distinct_" }))
        + End + NumberName + (KeepsPlace ? "_ByPlace" : "") + (IsNoList ? "_OneByOne" : "") + (AsksSelect ? "_OfEach" : "");

    /// <summary>How many <c>Take</c> and <c>Skip</c> there are before anything else. They say which part of the array or list is walked.</summary>
    public int Before => Steps.TakeWhile(static s => s is 'T' or 'K').Count();

    /// <summary>Whether each element of this part gives one. Then the first is known to be there, and so is their number.</summary>
    public bool KeepsAll => Steps.Skip(Before).All(static s => s == 'S');

    /// <summary>How many types it has from step to step: that of the source, and one more for each <c>Select</c>.</summary>
    public int Types => Steps.Count(static s => s == 'S') + 1;

    /// <summary>How many of them are type parameters.</summary>
    public int TypeParameters => HasNumber ? Types - 1 : Types;
}

/// <summary>
/// Compiled methods that walk a LINQ pipeline over an array or a list as .NET does: one element after the other goes through all steps, and what comes out is used at once.
/// </summary>
/// <remarks>
/// .NET's own code for that chooses its way by the type of what it is given, and hands the steps on from object to object. In place of it, a method is written here, instruction by
/// instruction, and is then translated as any other. <c>LinqTests</c> runs each of these methods beside .NET's own, and compares also which steps are called, in which order and with what.
/// </remarks>
internal static class LinqPipelines
{
    /// <summary>The name of the assembly, and of the class in it.</summary>
    public const string Space = "Linq", Class = "Pipeline";

    private const string Collections = "System.Collections.Generic";

    /// <summary>
    /// The order in which .NET runs the steps of a query, for steps in the order in which they are written. A <c>Take</c> or <c>Skip</c> goes before a <c>Select</c> when this one stands behind the array, another <c>Take</c> or
    /// <c>Skip</c>, or <c>Distinct</c>: .NET hands it on to them, and never calls the lambda for an element that is left out. Those next to each other become one.
    /// </summary>
    public static int[] OrderOf(string steps)
    {
        var order = new List<int>();
        for (int i = 0; i < steps.Length; i++)
        {
            int before = order.Count;
            while (steps[i] is 'T' or 'K' && before > 0 && steps[order[before - 1]] == 'S') before--;
            order.Insert(before == 0 || steps[order[before - 1]] is 'T' or 'K' or 'D' ? before : order.Count, i);
        }
        return [.. order];
    }

    /// <summary>
    /// Whether .NET may leave out a call of a lambda that the method written here makes, or make one that this leaves out. <c>Last</c> goes from the end of an array, and asks the last <c>Select</c> for one element only. A <c>Skip</c> or
    /// <c>Take</c> does not always need what a <c>Select</c> gives. And all this is another way when the program was built to be small (<c>System.Linq.Enumerable.IsSizeOptimized</c>).
    /// </summary>
    /// <param name="steps">The steps in the order in which they are written.</param>
    /// <param name="end">How the query ends.</param>
    public static bool MayLeaveOut(string steps, PipelineEnd end)
    {
        bool isFree = !steps.Any(static s => s is 'W' or 't' or 'k' or 'D');
        if (end is PipelineEnd.Last or PipelineEnd.LastOrDefault || (end == PipelineEnd.Any && isFree)) return true;
        if (steps.IndexOf('S', StringComparison.Ordinal) is >= 0 and var first && steps.IndexOfAny(['T', 'K'], first) >= 0) return true;
        // Two next to each other can leave nothing. Then .NET sees that at once, or asks for elements until the first of them has enough.
        int[] order = OrderOf(steps);
        for (int i = 1; i < order.Length; i++)
            if (steps[order[i]] is 'T' or 'K' && steps[order[i - 1]] is 'T' or 'K' && order.Take(i).Any(o => steps[o] is not ('T' or 'K'))) return true;
        return false;
    }

    /// <summary>The file with the method for a pipeline.</summary>
    public static byte[] Write(PipelineShape shape)
    {
        var writer = new Writer(shape);
        writer.WriteMethod();
        return writer.Finish();
    }

    private sealed class Writer
    {
        private readonly PipelineShape _shape;
        private readonly MetadataBuilder _metadata = new();
        private readonly BlobBuilder _bodies = new();
        private readonly InstructionEncoder _code = new(new BlobBuilder(), new ControlFlowBuilder());
        private readonly AssemblyReferenceHandle _core;
        private readonly Dictionary<string, TypeReferenceHandle> _types = [];
        private readonly List<Action<SignatureTypeEncoder>> _locals = [];

        public Writer(PipelineShape shape)
        {
            _shape = shape;
            byte[] name = SHA256.HashData(Encoding.UTF8.GetBytes(shape.Name));
            _metadata.AddModule(0, _metadata.GetOrAddString(Space + "." + Class + ".dll"), _metadata.GetOrAddGuid(new Guid(name.AsSpan(0, 16))), default, default);
            _metadata.AddAssembly(_metadata.GetOrAddString(Space + "." + Class), new Version(1, 0, 0, 0), default, default, default, AssemblyHashAlgorithm.None);
            _core = _metadata.AddAssemblyReference(_metadata.GetOrAddString("System.Private.CoreLib"), new Version(1, 0, 0, 0), default, default, default, default);
        }

        // ---- types ------------------------------------------------------------------------

        private TypeReferenceHandle Named(string space, string name)
        {
            if (!_types.TryGetValue(name, out TypeReferenceHandle known)) _types.Add(name, known = _metadata.AddTypeReference(_core, _metadata.GetOrAddString(space), _metadata.GetOrAddString(name)));
            return known;
        }

        /// <summary>The type of what a step is given or gives.</summary>
        private void Element(SignatureTypeEncoder type, int number)
        {
            if (number < _shape.TypeParameters) type.GenericMethodTypeParameter(number);
            else if (_shape.IsDecimal) type.Type(Named("System", "Decimal"), true);
            else type.PrimitiveType((PrimitiveTypeCode)_shape.Number!);
        }

        private void Generic(SignatureTypeEncoder type, string space, string name, params Action<SignatureTypeEncoder>[] arguments)
        {
            GenericTypeArgumentsEncoder of = type.GenericInstantiation(Named(space, name), arguments.Length, false);
            foreach (Action<SignatureTypeEncoder> argument in arguments) argument(of.AddArgument());
        }

        private void Source(SignatureTypeEncoder type) => Generic(type, Collections, "IReadOnlyList`1", t => Element(t, 0));

        private void ListOf(SignatureTypeEncoder type, int element) => Generic(type, Collections, "List`1", t => Element(t, element));

        /// <summary>For each step, the number of the type that it is given, and that of the type it gives.</summary>
        private (int From, int To) TypesOf(int step)
        {
            int from = _shape.Steps[..step].Count(static s => s == 'S');
            return (from, _shape.Steps[step] == 'S' ? from + 1 : from);
        }

        private void Step(SignatureTypeEncoder type, int step)
        {
            (int from, int to) = TypesOf(step);
            if (_shape.Steps[step] is 'T' or 'K') type.Int32();
            else Generic(type, "System", "Func`2", t => Element(t, from), t => { if (_shape.Steps[step] == 'S') Element(t, to); else t.Boolean(); });
        }

        /// <summary>The number of the argument that a step was given. The first one is the source, and <c>Distinct</c> has none.</summary>
        private int ArgumentOf(int step) => 1 + _shape.Steps[..step].Count(static s => s != 'D');

        private TypeSpecificationHandle Spec(Action<SignatureTypeEncoder> type)
        {
            var blob = new BlobBuilder();
            type(new BlobEncoder(blob).TypeSpecificationSignature());
            return _metadata.AddTypeSpecification(_metadata.GetOrAddBlob(blob));
        }

        // ---- calls ------------------------------------------------------------------------

        private MemberReferenceHandle Member(EntityHandle type, string name, bool isInstance, Action<ReturnTypeEncoder> result, params Action<SignatureTypeEncoder>[] parameters)
        {
            var blob = new BlobBuilder();
            new BlobEncoder(blob).MethodSignature(isInstanceMethod: isInstance).Parameters(parameters.Length, result, all =>
            {
                foreach (Action<SignatureTypeEncoder> parameter in parameters) parameter(all.AddParameter().Type());
            });
            return _metadata.AddMemberReference(type, _metadata.GetOrAddString(name), _metadata.GetOrAddBlob(blob));
        }

        private void CallOf(Action<SignatureTypeEncoder> type, string name, Action<ReturnTypeEncoder> result, params Action<SignatureTypeEncoder>[] parameters)
        {
            _code.OpCode(ILOpCode.Callvirt);
            _code.Token(Member(Spec(type), name, true, result, parameters));
        }

        private int Local(Action<SignatureTypeEncoder> type)
        {
            _locals.Add(type);
            return _locals.Count - 1;
        }

        private void LoadCount()
        {
            _code.LoadArgument(0);
            CallOf(t => Generic(t, Collections, "IReadOnlyCollection`1", e => Element(e, 0)), "get_Count", static r => r.Type().Int32());
        }

        // ---- the method -------------------------------------------------------------------

        /// <summary>A <c>Take</c> or <c>Skip</c> behind a filter, or several next to each other: how many come by before the first that it lets through, and after how many it is enough.</summary>
        /// <param name="First">The number of its first step.</param>
        /// <param name="Length">How many steps it has.</param>
        /// <param name="From">The variable with the first number, or -1 when that is the argument.</param>
        /// <param name="To">The same for the second.</param>
        /// <param name="Seen">The variable with the number of those that came by.</param>
        private sealed record Window(int First, int Length, int From, int To, int Seen);

        public void WriteMethod()
        {
            int last = _shape.Types - 1, before = _shape.Before;
            bool keepsAll = _shape.KeepsAll;
            bool isOrdered = _shape.End is PipelineEnd.Max or PipelineEnd.Min, isLast = _shape.End is PipelineEnd.Last or PipelineEnd.LastOrDefault, isSingle = _shape.End is PipelineEnd.Single or PipelineEnd.SingleOrDefault;
            // No lambda can tell here. Then these ends need no walk.
            bool needsNoWalk = keepsAll && (isLast || (_shape.Steps.Length == before && (isSingle || _shape.End == PipelineEnd.Count)) || (_shape.End == PipelineEnd.Any && !_shape.AsksSelect));
            LabelHandle body = _code.DefineLabel(), onward = _code.DefineLabel(), test = _code.DefineLabel(), done = _code.DefineLabel();
            int from = before > 0 ? Local(static t => t.Int32()) : -1, to = before > 0 ? Local(static t => t.Int32()) : -1;
            int index = Local(static t => t.Int32());
            int[] elements = [.. Enumerable.Range(0, _shape.Types).Select(n => Local(t => Element(t, n)))];
            // What the last step has kept is what comes out, or as many as there are.
            bool givesWhatIsKept = _shape.Steps.EndsWith('D') && _shape.End is PipelineEnd.Count or PipelineEnd.ToArray or PipelineEnd.ToList;
            int result = givesWhatIsKept ? -1 : _shape.End switch
            {
                PipelineEnd.Sum or PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.FirstOrDefault or PipelineEnd.LastOrDefault or PipelineEnd.SingleOrDefault => Local(t => Element(t, last)),
                PipelineEnd.Last or PipelineEnd.Single when !needsNoWalk && !_shape.KeepsPlace => Local(t => Element(t, last)),
                PipelineEnd.Count => Local(static t => t.Int32()),
                PipelineEnd.Average when _shape.Number == PrimitiveTypeCode.Int32 => Local(static t => t.Int64()),
                PipelineEnd.Average => Local(t => Element(t, last)),
                PipelineEnd.ToArray when keepsAll => Local(t => Element(t.SZArray(), last)),
                PipelineEnd.ToArray or PipelineEnd.ToList => Local(t => ListOf(t, last)),
                _ => -1,
            };
            bool isAverage = _shape.End == PipelineEnd.Average;
            // Of an array or a list, .NET begins with zero, and of all else with the first number. That can be seen of real numbers alone: zero and -0.0 make zero.
            bool beginsWithFirst = isAverage && (_shape.Steps.Length > 0 || _shape.IsNoList) && (_shape.IsDecimal || _shape.Number == PrimitiveTypeCode.Double);
            int count = isAverage && !keepsAll ? Local(static t => t.Int32()) : -1;
            int hasOne = (isOrdered || beginsWithFirst) && !keepsAll || ((_shape.End == PipelineEnd.Last || isSingle) && !needsNoWalk && !_shape.KeepsPlace) ? Local(static t => t.Boolean()) : -1;
            int place = _shape.KeepsPlace && !needsNoWalk ? Local(static t => t.Int32()) : -1;
            // What the steps keep from one element to the next.
            var windows = new Dictionary<int, Window>();
            var kept = new Dictionary<int, int>();
            for (int s = before; s < _shape.Steps.Length; s++)
            {
                if (_shape.Steps[s] == 'k') kept.Add(s, Local(static t => t.Boolean()));
                int given = TypesOf(s).From;
                if (_shape.Steps[s] == 'D') kept.Add(s, Local(t => ListOf(t, given)));
                if (_shape.Steps[s] is not ('T' or 'K') || _shape.Steps[s - 1] is 'T' or 'K') continue;
                int length = _shape.Steps[s..].TakeWhile(static l => l is 'T' or 'K').Count();
                windows.Add(s, new Window(s, length, length > 1 ? Local(static t => t.Int32()) : -1, length > 1 ? Local(static t => t.Int32()) : -1, Local(static t => t.Int32())));
            }
            int hasEnough = windows.Values.Any(w => _shape.Steps.Substring(w.First, w.Length).Contains('T')) ? Local(static t => t.Boolean()) : -1;

            if (before > 0)
            {
                _code.LoadConstantI4(0);
                _code.StoreLocal(from);
                LoadCount();
                _code.StoreLocal(to);
                Narrow(0, before, from, to);
            }
            if (needsNoWalk)
            {
                WithoutWalk();
                return;
            }
            Begin();
            _code.StoreLocal(index);
            foreach (int distinct in kept.Keys.Where(s => _shape.Steps[s] == 'D'))
            {
                _code.OpCode(ILOpCode.Newobj);
                _code.Token(Member(Spec(t => ListOf(t, TypesOf(distinct).From)), ".ctor", true, static r => r.Void()));
                _code.StoreLocal(kept[distinct]);
            }
            foreach (Window window in windows.Values) BeginWindow(window);
            _code.Branch(ILOpCode.Br, test);
            _code.MarkLabel(body);
            Steps(onward);
            Use();
            _code.MarkLabel(onward);
            if (hasEnough >= 0)
            {
                _code.LoadLocal(hasEnough);
                _code.Branch(ILOpCode.Brtrue, done);
            }
            _code.LoadLocal(index);
            _code.LoadConstantI4(1);
            _code.OpCode(ILOpCode.Add);
            _code.StoreLocal(index);
            _code.MarkLabel(test);
            _code.LoadLocal(index);
            LoadEnd();
            _code.Branch(ILOpCode.Blt, body);
            _code.MarkLabel(done);
            Finally();

            void LoadEnd()
            {
                if (before > 0) _code.LoadLocal(to);
                else LoadCount();
            }

            void LoadBegin()
            {
                if (before > 0) _code.LoadLocal(from);
                else _code.LoadConstantI4(0);
            }

            // What Take and Skip leave of the part between two numbers. Neither gets below the first or above the second.
            void Narrow(int first, int length, int low, int high)
            {
                for (int s = first; s < first + length; s++)
                {
                    LabelHandle next = _code.DefineLabel(), small = _code.DefineLabel();
                    if (_shape.Steps[s] == 'K')
                    {
                        // low += n, when n is above zero and there are as many.
                        _code.LoadArgument(ArgumentOf(s));
                        _code.LoadConstantI4(0);
                        _code.Branch(ILOpCode.Ble, next);
                        LoadArgumentAndRoom(s, low, high);
                        _code.Branch(ILOpCode.Blt, small);
                        _code.LoadLocal(high);
                        _code.StoreLocal(low);
                        _code.Branch(ILOpCode.Br, next);
                        _code.MarkLabel(small);
                        LoadSum(s, low);
                        _code.StoreLocal(low);
                    }
                    else
                    {
                        // high = low + n, when there are more, and nothing is left when n is not above zero.
                        LabelHandle some = _code.DefineLabel();
                        LoadArgumentAndRoom(s, low, high);
                        _code.Branch(ILOpCode.Bge, next);
                        _code.LoadArgument(ArgumentOf(s));
                        _code.LoadConstantI4(0);
                        _code.Branch(ILOpCode.Bgt, some);
                        _code.LoadLocal(low);
                        _code.StoreLocal(high);
                        _code.Branch(ILOpCode.Br, next);
                        _code.MarkLabel(some);
                        LoadSum(s, low);
                        _code.StoreLocal(high);
                    }
                    _code.MarkLabel(next);
                }

                void LoadArgumentAndRoom(int s, int low, int high)
                {
                    _code.LoadArgument(ArgumentOf(s));
                    _code.LoadLocal(high);
                    _code.LoadLocal(low);
                    _code.OpCode(ILOpCode.Sub);
                }

                void LoadSum(int s, int low)
                {
                    _code.LoadLocal(low);
                    _code.LoadArgument(ArgumentOf(s));
                    _code.OpCode(ILOpCode.Add);
                }
            }

            void BeginWindow(Window window)
            {
                if (window.Length > 1)
                {
                    _code.LoadConstantI4(0);
                    _code.StoreLocal(window.From);
                    _code.LoadConstantI4(int.MaxValue);
                    _code.StoreLocal(window.To);
                    Narrow(window.First, window.Length, window.From, window.To);
                }
                _code.LoadConstantI4(0);
                _code.StoreLocal(window.Seen);
                if (!_shape.Steps.Substring(window.First, window.Length).Contains('T')) return;
                // Nothing at all is asked for then.
                if (window.Length > 1) _code.LoadLocal(window.To); else _code.LoadArgument(ArgumentOf(window.First));
                if (window.Length > 1) _code.LoadLocal(window.From); else _code.LoadConstantI4(0);
                _code.Branch(ILOpCode.Ble, done);
            }

            // How it ends when the number of elements says all.
            void WithoutWalk()
            {
                LabelHandle some = _code.DefineLabel(), one = _code.DefineLabel();
                switch (_shape.End)
                {
                    case PipelineEnd.Count:
                        LoadNumber();
                        _code.OpCode(ILOpCode.Ret);
                        return;
                    case PipelineEnd.Any:
                        LoadNumber();
                        _code.LoadConstantI4(0);
                        _code.OpCode(ILOpCode.Cgt);
                        _code.OpCode(ILOpCode.Ret);
                        return;
                }
                LoadNumber();
                _code.LoadConstantI4(0);
                _code.Branch(ILOpCode.Bgt, some);
                if (result >= 0) GiveDefault();
                else ThrowEmpty();
                _code.MarkLabel(some);
                if (isSingle)
                {
                    LoadNumber();
                    _code.LoadConstantI4(1);
                    _code.Branch(ILOpCode.Beq, one);
                    ThrowEmpty();
                    _code.MarkLabel(one);
                    LoadBegin();
                }
                else
                {
                    LoadEnd();
                    _code.LoadConstantI4(1);
                    _code.OpCode(ILOpCode.Sub);
                }
                _code.StoreLocal(index);
                Steps(default);
                _code.LoadLocal(elements[last]);
                _code.OpCode(ILOpCode.Ret);
            }

            void BeginWithDefault()
            {
                _code.LoadLocalAddress(result);
                _code.OpCode(ILOpCode.Initobj);
                _code.Token(Spec(t => Element(t, last)));
            }

            void GiveDefault()
            {
                BeginWithDefault();
                _code.LoadLocal(result);
                _code.OpCode(ILOpCode.Ret);
            }

            // What there is before the first round, and the number of the first element on the stack.
            void Begin()
            {
                switch (givesWhatIsKept ? default(PipelineEnd?) : _shape.End)
                {
                    case PipelineEnd.Sum when _shape.IsDecimal:
                        for (int i = 0; i < 5; i++) _code.LoadConstantI4(0);
                        _code.OpCode(ILOpCode.Newobj);
                        _code.Token(Member(Named("System", "Decimal"), ".ctor", true, static r => r.Void(), static t => t.Int32(), static t => t.Int32(), static t => t.Int32(), static t => t.Boolean(), static t => t.Byte()));
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Sum:
                        if (_shape.Number == PrimitiveTypeCode.Double) _code.LoadConstantR8(0);
                        else if (_shape.Number == PrimitiveTypeCode.Int64) _code.LoadConstantI8(0);
                        else _code.LoadConstantI4(0);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Count:
                        _code.LoadConstantI4(0);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Average when !beginsWithFirst:
                        if (keepsAll) RequireSome();
                        if (_shape.Number == PrimitiveTypeCode.Int32) _code.LoadConstantI8(0);
                        else LoadNothing();
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average when keepsAll:
                        RequireSome();
                        LoadBegin();
                        _code.StoreLocal(index);
                        Steps(default);
                        _code.LoadLocal(elements[last]);
                        _code.StoreLocal(result);
                        if (before > 0) _code.LoadLocal(from);
                        _code.LoadConstantI4(1);
                        if (before > 0) _code.OpCode(ILOpCode.Add);
                        return;
                    case PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average:
                        _code.LoadConstantI4(0);
                        _code.StoreLocal(hasOne);
                        // Nobody reads it before there is one.
                        LoadNothing();
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.LastOrDefault when place < 0:
                        BeginWithDefault();
                        break;
                    case PipelineEnd.Last or PipelineEnd.LastOrDefault or PipelineEnd.Single or PipelineEnd.SingleOrDefault:
                        _code.LoadConstantI4(place >= 0 ? -1 : 0);
                        _code.StoreLocal(place >= 0 ? place : hasOne);
                        break;
                    case PipelineEnd.ToArray when keepsAll:
                        LoadNumber();
                        _code.OpCode(ILOpCode.Newarr);
                        _code.Token(Spec(t => Element(t, last)));
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.ToArray or PipelineEnd.ToList:
                        _code.OpCode(ILOpCode.Newobj);
                        _code.Token(Member(Spec(t => ListOf(t, last)), ".ctor", true, static r => r.Void()));
                        _code.StoreLocal(result);
                        break;
                }
                LoadBegin();
            }

            void LoadNothing()
            {
                if (_shape.IsDecimal)
                {
                    for (int i = 0; i < 5; i++) _code.LoadConstantI4(0);
                    _code.OpCode(ILOpCode.Newobj);
                    _code.Token(Member(Named("System", "Decimal"), ".ctor", true, static r => r.Void(), static t => t.Int32(), static t => t.Int32(), static t => t.Int32(), static t => t.Boolean(), static t => t.Byte()));
                }
                else if (_shape.Number is PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64)
                {
                    _code.LoadConstantI8(0);
                }
                else if (_shape.Number == PrimitiveTypeCode.Double)
                {
                    _code.LoadConstantR8(0);
                }
                else
                {
                    _code.LoadConstantI4(0);
                }
            }

            void LoadElement(int at)
            {
                _code.LoadArgument(0);
                _code.LoadLocal(at);
                CallOf(Source, "get_Item", static r => r.Type().GenericTypeParameter(0), static t => t.Int32());
            }

            // One element goes through all steps. One that a step leaves out ends the round, and TakeWhile can end the walk.
            void Steps(LabelHandle leftOut)
            {
                LoadElement(index);
                _code.StoreLocal(elements[0]);
                for (int s = before; s < _shape.Steps.Length; s++)
                {
                    int step = s;
                    (int given, int made) = TypesOf(step);
                    if (_shape.Steps[step] is 'T' or 'K')
                    {
                        if (windows.TryGetValue(step, out Window? window)) Pass(window, leftOut);
                        continue;
                    }
                    if (_shape.Steps[step] == 'D')
                    {
                        // The first one of its value stays.
                        LoadAll();
                        CallOf(t => ListOf(t, given), "Contains", static r => r.Type().Boolean(), static t => t.GenericTypeParameter(0));
                        _code.Branch(ILOpCode.Brtrue, leftOut);
                        LoadAll();
                        CallOf(t => ListOf(t, given), "Add", static r => r.Void(), static t => t.GenericTypeParameter(0));
                        continue;
                    }
                    LabelHandle begun = _code.DefineLabel();
                    if (_shape.Steps[step] == 'k')
                    {
                        _code.LoadLocal(kept[step]);
                        _code.Branch(ILOpCode.Brtrue, begun);
                    }
                    _code.LoadArgument(ArgumentOf(step));
                    _code.LoadLocal(elements[given]);
                    CallOf(t => Step(t, step), "Invoke", static r => r.Type().GenericTypeParameter(1), static t => t.GenericTypeParameter(0));
                    if (_shape.Steps[step] == 'S')
                    {
                        _code.StoreLocal(elements[made]);
                    }
                    else if (_shape.Steps[step] == 't')
                    {
                        _code.Branch(ILOpCode.Brfalse, done);
                    }
                    else if (_shape.Steps[step] == 'k')
                    {
                        _code.Branch(ILOpCode.Brtrue, leftOut);
                        _code.LoadConstantI4(1);
                        _code.StoreLocal(kept[step]);
                        _code.MarkLabel(begun);
                    }
                    else if (_shape.End == PipelineEnd.All && step == _shape.Steps.Length - 1) _code.Branch(ILOpCode.Brtrue, leftOut);
                    else
                    {
                        _code.Branch(ILOpCode.Brfalse, leftOut);
                    }

                    void LoadAll()
                    {
                        _code.LoadLocal(kept[step]);
                        _code.LoadLocal(elements[given]);
                    }
                }
            }

            // One element comes by. Behind the last one that Take lets through, nobody asks for another.
            void Pass(Window window, LabelHandle leftOut)
            {
                string steps = _shape.Steps.Substring(window.First, window.Length);
                LabelHandle isIn = _code.DefineLabel(), isNotLast = _code.DefineLabel();
                if (steps.Contains('K'))
                {
                    _code.LoadLocal(window.Seen);
                    if (window.Length > 1) _code.LoadLocal(window.From); else _code.LoadArgument(ArgumentOf(window.First));
                    _code.Branch(ILOpCode.Bge, isIn);
                    CountOne();
                    _code.Branch(ILOpCode.Br, leftOut);
                    _code.MarkLabel(isIn);
                }
                if (!steps.Contains('T')) return;
                CountOne();
                _code.LoadLocal(window.Seen);
                if (window.Length > 1) _code.LoadLocal(window.To); else _code.LoadArgument(ArgumentOf(window.First));
                _code.Branch(ILOpCode.Blt, isNotLast);
                _code.LoadConstantI4(1);
                _code.StoreLocal(hasEnough);
                _code.MarkLabel(isNotLast);

                void CountOne()
                {
                    _code.LoadLocal(window.Seen);
                    _code.LoadConstantI4(1);
                    _code.OpCode(ILOpCode.Add);
                    _code.StoreLocal(window.Seen);
                }
            }

            void Use()
            {
                if (givesWhatIsKept) return;
                switch (_shape.End)
                {
                    case PipelineEnd.Sum:
                        _code.LoadLocal(result);
                        _code.LoadLocal(elements[last]);
                        if (_shape.IsDecimal) CallOfDecimal("op_Addition", static r => r.Type());
                        else _code.OpCode(_shape.Number == PrimitiveTypeCode.Double ? ILOpCode.Add : ILOpCode.Add_ovf);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Count:
                        // There are never more than an array can have.
                        _code.LoadLocal(result);
                        _code.LoadConstantI4(1);
                        _code.OpCode(ILOpCode.Add);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Average:
                        LabelHandle isFirst = _code.DefineLabel(), isAdded = _code.DefineLabel();
                        if (hasOne >= 0)
                        {
                            _code.LoadLocal(hasOne);
                            _code.Branch(ILOpCode.Brfalse, isFirst);
                        }
                        _code.LoadLocal(result);
                        _code.LoadLocal(elements[last]);
                        if (_shape.IsDecimal)
                        {
                            CallOfDecimal("op_Addition", static r => r.Type());
                        }
                        else
                        {
                            if (_shape.Number == PrimitiveTypeCode.Int32) _code.OpCode(ILOpCode.Conv_i8);
                            // There are fewer numbers of 32 bits than would reach the end of a long.
                            _code.OpCode(_shape.Number == PrimitiveTypeCode.Int64 ? ILOpCode.Add_ovf : ILOpCode.Add);
                        }
                        _code.StoreLocal(result);
                        if (hasOne >= 0)
                        {
                            _code.Branch(ILOpCode.Br, isAdded);
                            _code.MarkLabel(isFirst);
                            _code.LoadLocal(elements[last]);
                            _code.StoreLocal(result);
                            _code.LoadConstantI4(1);
                            _code.StoreLocal(hasOne);
                            _code.MarkLabel(isAdded);
                        }
                        if (keepsAll) break;
                        _code.LoadLocal(count);
                        _code.LoadConstantI4(1);
                        _code.OpCode(ILOpCode.Add);
                        _code.StoreLocal(count);
                        break;
                    case PipelineEnd.Any or PipelineEnd.All:
                        _code.LoadConstantI4(_shape.End == PipelineEnd.Any ? 1 : 0);
                        _code.OpCode(ILOpCode.Ret);
                        break;
                    case PipelineEnd.First or PipelineEnd.FirstOrDefault:
                        _code.LoadLocal(elements[last]);
                        _code.OpCode(ILOpCode.Ret);
                        break;
                    case PipelineEnd.Max or PipelineEnd.Min:
                        LabelHandle take = _code.DefineLabel();
                        if (!keepsAll)
                        {
                            _code.LoadLocal(hasOne);
                            _code.Branch(ILOpCode.Brfalse, take);
                        }
                        _code.LoadLocal(elements[last]);
                        _code.LoadLocal(result);
                        if (_shape.IsDecimal)
                        {
                            CallOfDecimal(_shape.End == PipelineEnd.Max ? "op_GreaterThan" : "op_LessThan", null);
                            _code.Branch(ILOpCode.Brfalse, onward);
                        }
                        else
                        {
                            _code.Branch(_shape.End == PipelineEnd.Max ? _shape.IsUnsigned ? ILOpCode.Ble_un : ILOpCode.Ble : _shape.IsUnsigned ? ILOpCode.Bge_un : ILOpCode.Bge, onward);
                        }
                        _code.MarkLabel(take);
                        _code.LoadLocal(elements[last]);
                        _code.StoreLocal(result);
                        if (keepsAll) break;
                        _code.LoadConstantI4(1);
                        _code.StoreLocal(hasOne);
                        break;
                    case PipelineEnd.Last or PipelineEnd.LastOrDefault or PipelineEnd.Single or PipelineEnd.SingleOrDefault:
                        LabelHandle isAlone = _code.DefineLabel();
                        if (isSingle)
                        {
                            _code.LoadLocal(place >= 0 ? place : hasOne);
                            if (place >= 0) _code.LoadConstantI4(0);
                            _code.Branch(place >= 0 ? ILOpCode.Blt : ILOpCode.Brfalse, isAlone);
                            ThrowEmpty();
                            _code.MarkLabel(isAlone);
                        }
                        if (place >= 0)
                        {
                            _code.LoadLocal(index);
                            _code.StoreLocal(place);
                            break;
                        }
                        _code.LoadLocal(elements[last]);
                        _code.StoreLocal(result);
                        if (hasOne < 0) break;
                        _code.LoadConstantI4(1);
                        _code.StoreLocal(hasOne);
                        break;
                    case PipelineEnd.ToArray when keepsAll:
                        _code.LoadLocal(result);
                        _code.LoadLocal(index);
                        if (before > 0)
                        {
                            _code.LoadLocal(from);
                            _code.OpCode(ILOpCode.Sub);
                        }
                        _code.LoadLocal(elements[last]);
                        _code.OpCode(ILOpCode.Stelem);
                        _code.Token(Spec(t => Element(t, last)));
                        break;
                    case PipelineEnd.ToArray or PipelineEnd.ToList:
                        _code.LoadLocal(result);
                        _code.LoadLocal(elements[last]);
                        CallOf(t => ListOf(t, last), "Add", static r => r.Void(), static t => t.GenericTypeParameter(0));
                        break;
                }
            }

            void Finally()
            {
                if (givesWhatIsKept)
                {
                    _code.LoadLocal(kept[_shape.Steps.Length - 1]);
                    if (_shape.End == PipelineEnd.Count) CallOf(t => ListOf(t, last), "get_Count", static r => r.Type().Int32());
                    if (_shape.End == PipelineEnd.ToArray) CallOf(t => ListOf(t, last), "ToArray", static r => r.Type().SZArray().GenericTypeParameter(0));
                    _code.OpCode(ILOpCode.Ret);
                    return;
                }
                switch (_shape.End)
                {
                    case PipelineEnd.First:
                        ThrowEmpty();
                        return;
                    case PipelineEnd.Any or PipelineEnd.All:
                        _code.LoadConstantI4(_shape.End == PipelineEnd.Any ? 0 : 1);
                        break;
                    case PipelineEnd.FirstOrDefault:
                        _code.LoadLocalAddress(result);
                        _code.OpCode(ILOpCode.Initobj);
                        _code.Token(Spec(t => Element(t, last)));
                        _code.LoadLocal(result);
                        break;
                    case PipelineEnd.Average:
                        if (!keepsAll) RequireSome();
                        _code.LoadLocal(result);
                        if (_shape.IsDecimal)
                        {
                            LoadNumber();
                            _code.OpCode(ILOpCode.Call);
                            _code.Token(Member(Named("System", "Decimal"), "op_Implicit", false, r => r.Type().Type(Named("System", "Decimal"), true), static t => t.Int32()));
                            CallOfDecimal("op_Division", static r => r.Type());
                            break;
                        }
                        if (_shape.Number != PrimitiveTypeCode.Double) _code.OpCode(ILOpCode.Conv_r8);
                        LoadNumber();
                        _code.OpCode(ILOpCode.Conv_r8);
                        _code.OpCode(ILOpCode.Div);
                        break;
                    case PipelineEnd.Last or PipelineEnd.LastOrDefault or PipelineEnd.Single or PipelineEnd.SingleOrDefault when place >= 0:
                        LabelHandle isThere = _code.DefineLabel();
                        _code.LoadLocal(place);
                        _code.LoadConstantI4(0);
                        _code.Branch(ILOpCode.Bge, isThere);
                        if (result >= 0) GiveDefault();
                        else ThrowEmpty();
                        _code.MarkLabel(isThere);
                        LoadElement(place);
                        break;
                    case PipelineEnd.ToArray when !keepsAll:
                        _code.LoadLocal(result);
                        CallOf(t => ListOf(t, last), "ToArray", static r => r.Type().SZArray().GenericTypeParameter(0));
                        break;
                    default:
                        if (hasOne >= 0)
                        {
                            LabelHandle some = _code.DefineLabel();
                            _code.LoadLocal(hasOne);
                            _code.Branch(ILOpCode.Brtrue, some);
                            if (_shape.End == PipelineEnd.SingleOrDefault) GiveDefault();
                            else ThrowEmpty();
                            _code.MarkLabel(some);
                        }
                        _code.LoadLocal(result);
                        break;
                }
                _code.OpCode(ILOpCode.Ret);
            }

            // How many there are, or were when some are left out.
            void LoadNumber()
            {
                if (!keepsAll)
                {
                    _code.LoadLocal(count);
                    return;
                }
                LoadEnd();
                if (before == 0) return;
                _code.LoadLocal(from);
                _code.OpCode(ILOpCode.Sub);
            }

            void RequireSome()
            {
                LabelHandle some = _code.DefineLabel();
                LoadNumber();
                _code.Branch(ILOpCode.Brtrue, some);
                ThrowEmpty();
                _code.MarkLabel(some);
            }

            void ThrowEmpty()
            {
                _code.OpCode(ILOpCode.Newobj);
                _code.Token(Member(Named("System", "InvalidOperationException"), ".ctor", true, static r => r.Void()));
                _code.OpCode(ILOpCode.Throw);
            }

            void CallOfDecimal(string name, Func<ReturnTypeEncoder, SignatureTypeEncoder>? result)
            {
                void Decimal(SignatureTypeEncoder type) => type.Type(Named("System", "Decimal"), true);
                _code.OpCode(ILOpCode.Call);
                _code.Token(Member(Named("System", "Decimal"), name, false, r => { if (result is null) r.Type().Boolean(); else Decimal(result(r)); }, Decimal, Decimal));
            }
        }

        // ---- the file ---------------------------------------------------------------------

        public byte[] Finish()
        {
            var locals = new BlobBuilder();
            LocalVariablesEncoder variables = new BlobEncoder(locals).LocalVariableSignature(_locals.Count);
            foreach (Action<SignatureTypeEncoder> local in _locals) local(variables.AddVariable().Type());
            int body = new MethodBodyStreamEncoder(_bodies).AddMethodBody(_code, 8, _metadata.AddStandaloneSignature(_metadata.GetOrAddBlob(locals)), MethodBodyAttributes.InitLocals);

            var signature = new BlobBuilder();
            new BlobEncoder(signature).MethodSignature(SignatureCallingConvention.Default, _shape.TypeParameters, false).Parameters(ArgumentOf(_shape.Steps.Length), Result, all =>
            {
                Source(all.AddParameter().Type());
                for (int s = 0; s < _shape.Steps.Length; s++)
                    if (_shape.Steps[s] != 'D') Step(all.AddParameter().Type(), s);
            });
            ParameterHandle first = _metadata.AddParameter(ParameterAttributes.None, _metadata.GetOrAddString("source"), 1);
            for (int s = 0; s < _shape.Steps.Length; s++)
                if (_shape.Steps[s] != 'D') _metadata.AddParameter(ParameterAttributes.None, _metadata.GetOrAddString($"step{s + 1}"), ArgumentOf(s) + 1);
            MethodDefinitionHandle method = _metadata.AddMethodDefinition(MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, MethodImplAttributes.IL,
                _metadata.GetOrAddString(_shape.Name), _metadata.GetOrAddBlob(signature), body, first);
            for (int t = 0; t < _shape.TypeParameters; t++) _metadata.AddGenericParameter(method, GenericParameterAttributes.None, _metadata.GetOrAddString($"T{t + 1}"), t);
            _metadata.AddTypeDefinition(default, default, _metadata.GetOrAddString("<Module>"), default, MetadataTokens.FieldDefinitionHandle(1), method);
            _metadata.AddTypeDefinition(TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, _metadata.GetOrAddString(Space), _metadata.GetOrAddString(Class),
                Named("System", "Object"), MetadataTokens.FieldDefinitionHandle(1), method);

            var file = new BlobBuilder();
            new ManagedPEBuilder(PEHeaderBuilder.CreateLibraryHeader(), new MetadataRootBuilder(_metadata), _bodies, deterministicIdProvider: static _ => new BlobContentId(Guid.Empty, 1)).Serialize(file);
            return file.ToArray();
        }

        private void Result(ReturnTypeEncoder result)
        {
            int last = _shape.Types - 1;
            switch (_shape.End)
            {
                case PipelineEnd.Count:
                    result.Type().Int32();
                    break;
                case PipelineEnd.Average when !_shape.IsDecimal:
                    result.Type().Double();
                    break;
                case PipelineEnd.Any or PipelineEnd.All:
                    result.Type().Boolean();
                    break;
                case PipelineEnd.ToArray:
                    Element(result.Type().SZArray(), last);
                    break;
                case PipelineEnd.ToList:
                    ListOf(result.Type(), last);
                    break;
                default:
                    Element(result.Type(), last);
                    break;
            }
        }
    }
}
