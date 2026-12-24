// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Threading;

namespace Diesis.Cli.Changed;

/// <summary>What a declaration of the new export is to the record.</summary>
internal enum Status : byte
{
    /// <summary>The record has the same declaration, and everything it rests on is unchanged too.</summary>
    Unchanged,

    /// <summary>The record has no declaration of this name or a different one.</summary>
    Changed,

    /// <summary>The record has the same line, but something it rests on is not unchanged.</summary>
    Affected,
}

/// <summary>
/// The new export next to the record: which declarations are the same ones, all the way down.
/// </summary>
/// <remarks>
/// <para>
/// The two files have the same bytes up to the line of some declaration. After it every index may
/// be another, so the lines are compared by what they mean. A name is the same if its components
/// are, a level or a term if it is made of the same parts in the same way, down to the common
/// beginning. A declaration is the same if its line is, with every index replaced by what it stands
/// for. All of that is compared exactly; no digest decides.
/// </para>
/// <para>
/// A declaration that is the same and names, anywhere in its terms, only constants whose
/// declarations are unchanged, is <see cref="Status.Unchanged"/>. By induction over the file it then
/// has the same cone as the one the kernel accepted. Two terms that this does not recognise as the
/// same, although they are, cost a check and nothing else.
/// </para>
/// <para>
/// Binder names, the mark of a let and the brackets of a binder are not compared, as they are not
/// part of a fingerprint (docs/design.md, section 9.3). For an inductive declaration the brackets
/// are, because its recursors are compared with them in view.
/// </para>
/// </remarks>
internal sealed class Changes
{
    private readonly CheckRecord _record;
    private readonly ExportTables _now;
    private readonly int _jobs;
    private readonly uint _names, _levels, _terms;

    // The record from the common beginning on.
    private readonly byte[] _oldKind;
    private readonly uint[] _oldA, _oldB, _oldFurther;
    private readonly NameMatch _name;
    private readonly uint[] _level;

    /// <summary>For each new term the old one that was found to be the same, plus one. Threads may
    /// find the same one twice. A term that is found is never taken back.</summary>
    private readonly uint[] _same;

    // Of the record, for all of its declarations.
    private readonly Place[] _oldPlaces;
    private readonly uint[] _oldSkeleton, _oldNumbers;

    /// <summary>For each name of the new export the declaration that introduces it, or -1.</summary>
    public int[] Owner { get; }

    /// <summary>For each declaration after the common beginning.</summary>
    public Status[] States { get; }

    public int DeclarationsBefore => _now.DeclarationsBefore;
    public int DeclarationCount => _now.DeclarationsBefore + _now.Declarations.Length;
    public int ChangedCount { get; private set; }
    public int AffectedCount { get; private set; }

    /// <summary>The declarations of the record that the new export has under no name.</summary>
    public List<int> Removed { get; } = [];

    /// <summary>The declarations of the constants that the kernel finds by name, of those that the new export has.</summary>
    public List<int> KnownByName { get; } = [];

    /// <summary>The ids of those names in the new export (<see cref="Changed.KnownNames"/>).</summary>
    public uint[] KnownNames { get; private set; } = [];

    /// <summary>
    /// Whether every constant that a term of the new export names is declared before the term or by
    /// the declaration it stands before. Only of such an export a record is written.
    /// </summary>
    public bool EveryConstantDeclared { get; private set; } = true;

    /// <summary>The names of the new export that the record does not have.</summary>
    public IReadOnlyList<uint> NamesAdded => _name.New;

    /// <summary>Whether the record has this level of the new export.</summary>
    public bool IsLevelKnown(uint level) => LevelAt(_level, level) != NameMatch.None;

    /// <summary>Whether this term of the new export was found to be one of the record's.</summary>
    public bool IsTermKnown(uint term) => term < _terms || _same[term - _terms] != 0;

    private NameParts NewNames => new(_names, _now.NamePrefix, _now.NameEnd, _now.Text, _now.Start.Text);

    public Changes(CheckRecord record, ExportTables now, int jobs)
    {
        _record = record;
        _now = now;
        _jobs = jobs;
        Place start = now.Start;
        _names = start.Names;
        _levels = start.Levels;
        _terms = start.Terms;

        _oldPlaces = record.Declarations.Part(0, record.Declarations.Count, jobs);
        _oldSkeleton = record.Skeleton.Part(0, record.Skeleton.Count, jobs);
        _oldNumbers = record.Numbers.Part(0, record.Numbers.Count, jobs);
        var oldNames = new NameParts(start.Names,
            record.NamePrefix.Part(start.Names, record.NamePrefix.Count, jobs),
            record.NameEnd.Part(start.Names, record.NameEnd.Count, jobs),
            record.Text.Part((long)start.Text, record.Text.Count, jobs), start.Text);

        // Names are compared one after the other, while the other threads read the terms.
        byte[] oldKind = [];
        uint[] oldA = [], oldB = [], oldFurther = [];
        NameMatch? names = null;
        Workers.Run(Math.Min(jobs, 2), job =>
        {
            if (job == 0) names = new NameMatch(oldNames, NewNames, record.NamePrefix, OneName, jobs);
            if (job == 1 || jobs == 1)
            {
                int others = Math.Max(1, jobs - 1);
                oldKind = record.TermKind.Part(start.Terms, record.TermKind.Count, others);
                oldA = record.TermA.Part(start.Terms, record.TermA.Count, others);
                oldB = record.TermB.Part(start.Terms, record.TermB.Count, others);
                oldFurther = record.Further.Part(start.Further, record.Further.Count, others);
            }
        });
        (_name, _oldKind, _oldA, _oldB, _oldFurther) = (names!, oldKind, oldA, oldB, oldFurther);
        _level = MatchLevels();
        _same = new uint[now.TermKind.Length];

        var oldOwner = OldOwners();
        Owner = new int[start.Names + (uint)now.NamePrefix.Length + 1];
        for (int name = 0; name < Owner.Length; name++)
            Owner[name] = name <= _names && oldOwner[name] < now.DeclarationsBefore ? oldOwner[name] : -1;
        States = new Status[now.Declarations.Length];

        var oldOf = new int[now.Declarations.Length];
        CompareDeclarations(oldOwner, oldOf);
        FollowConstants(oldOwner, oldOf);

        var kept = new HashSet<int>();
        foreach (int old in oldOf)
            if (old >= 0) kept.Add(old);
        for (int old = now.DeclarationsBefore; old < _oldPlaces.Length; old++)
            if (!kept.Contains(old)) Removed.Add(old);
    }

    // ---- the new export as a whole ---------------------------------------------------------

    /// <summary>One name of the common beginning, as a list of its own.</summary>
    private NameParts OneName(uint name)
    {
        ulong start = name == 1 ? 0 : _record.NameEnd[name - 2] & ~ExportLines.NumericComponent;
        ulong end = _record.NameEnd[name - 1];
        var text = new byte[(end & ~ExportLines.NumericComponent) - start];
        for (int i = 0; i < text.Length; i++) text[i] = _record.Text[(long)start + i];
        return new NameParts(name - 1, [_record.NamePrefix[name - 1]], [end], text, start);
    }

    public Place PlaceAfter(int declaration)
        => declaration < 0 ? new Place(_record.Header.Length, 0, 0, 0, 0, 0, 0)
            : declaration < DeclarationsBefore ? _oldPlaces[declaration]
            : _now.Declarations[declaration - DeclarationsBefore];

    /// <summary>What kind of declaration it is, of the new export or of the record.</summary>
    public string KindOf(int declaration, bool old = false)
        => _record.Skeletons.Kind((int)(old || declaration < DeclarationsBefore
            ? _oldSkeleton[declaration] : _now.Skeleton[declaration - DeclarationsBefore]));

    /// <summary>The numbers in the line of a declaration, and what each refers to.</summary>
    public ReadOnlySpan<uint> NumbersOf(int declaration, out ReadOnlySpan<NumberClass> classes)
    {
        if (declaration < DeclarationsBefore) return OldNumbersOf(declaration, out classes);
        int i = declaration - DeclarationsBefore;
        classes = _record.Skeletons.Classes((int)_now.Skeleton[i]);
        ulong before = _now.Start.Numbers;
        return _now.Numbers.AsSpan((int)((i == 0 ? before : _now.Declarations[i - 1].Numbers) - before), classes.Length);
    }

    private ReadOnlySpan<uint> OldNumbersOf(int declaration, out ReadOnlySpan<NumberClass> classes)
    {
        classes = _record.Skeletons.Classes((int)_oldSkeleton[declaration]);
        return _oldNumbers.AsSpan(declaration == 0 ? 0 : (int)_oldPlaces[declaration - 1].Numbers, classes.Length);
    }

    public byte TermKindOf(uint term) => term < _terms ? _record.TermKind[term] : _now.TermKind[term - _terms];
    public uint TermAOf(uint term) => term < _terms ? _record.TermA[term] : _now.TermA[term - _terms];
    public uint TermBOf(uint term) => term < _terms ? _record.TermB[term] : _now.TermB[term - _terms];
    public uint FurtherAt(uint at) => at < _now.Start.Further ? _record.Further[at] : _now.Further[at - _now.Start.Further];

    public uint TermsBefore => _terms;
    public uint LevelsBefore => _levels;
    public uint TermCount => _terms + (uint)_now.TermKind.Length;
    public uint NameCount => _names + (uint)_now.NamePrefix.Length;
    public uint LevelCount => _levels + (uint)_now.LevelKind.Length;

    public uint PrefixOf(uint name) => name <= _names ? _record.NamePrefix[name - 1] : _now.NamePrefix[name - _names - 1];

    public (LevelKind Kind, uint A, uint B) LevelOf(uint level)
        => level <= _levels
            ? ((LevelKind)_record.LevelKind[level - 1], _record.LevelA[level - 1], _record.LevelB[level - 1])
            : ((LevelKind)_now.LevelKind[level - _levels - 1], _now.LevelA[level - _levels - 1], _now.LevelB[level - _levels - 1]);

    /// <summary>The name a declaration goes by: its own, or the last of the types of an inductive one.</summary>
    public static uint NameOf(ReadOnlySpan<uint> numbers, ReadOnlySpan<NumberClass> classes)
        => numbers[classes.LastIndexOf(NumberClass.Introduced)];

    /// <summary>A name of the new export, or of the record, in the table given.</summary>
    public NameId Intern(NameTable names, uint name, bool old = false)
    {
        var chain = new Stack<NameParts>();
        while (name != 0)
        {
            NameParts one = old || name <= _names ? OneName(name)
                : new NameParts(name - 1, [_now.NamePrefix[name - _names - 1]], [_now.NameEnd[name - _names - 1]],
                    _now.Text[(int)(TextStart(name) - _now.Start.Text)..(int)((_now.NameEnd[name - _names - 1] & ~ExportLines.NumericComponent) - _now.Start.Text)],
                    TextStart(name));
            chain.Push(one);
            name = one.Prefix[0];
        }
        NameId id = NameId.Anonymous;
        while (chain.TryPop(out NameParts one))
        {
            ReadOnlySpan<byte> component = one.Component(0, out bool number);
            id = number ? names.Num(id, System.Buffers.Binary.BinaryPrimitives.ReadInt64LittleEndian(component))
                : names.Str(id, System.Text.Encoding.UTF8.GetString(component));
        }
        return id;
    }

    private ulong TextStart(uint name)
        => name - _names == 1 ? _now.Start.Text : _now.NameEnd[name - _names - 2] & ~ExportLines.NumericComponent;

    public NameId InternDeclaration(NameTable names, int declaration, bool old = false)
    {
        ReadOnlySpan<uint> numbers = old ? OldNumbersOf(declaration, out ReadOnlySpan<NumberClass> classes) : NumbersOf(declaration, out classes);
        return Intern(names, NameOf(numbers, classes), old);
    }

    // ---- names and levels ------------------------------------------------------------------

    private uint[] MatchLevels()
    {
        var to = new uint[_now.LevelKind.Length];
        if (to.Length == 0) return to;
        var old = new Dictionary<(byte, uint, uint), uint>();
        for (uint i = 0; i < _record.LevelKind.Count; i++)
            old.TryAdd((_record.LevelKind[i], _record.LevelA[i], _record.LevelB[i]), i + 1);
        for (int i = 0; i < to.Length; i++)
        {
            byte kind = _now.LevelKind[i];
            uint a = kind == (byte)Diesis.LevelKind.Param ? _name[_now.LevelA[i]] : LevelAt(to, _now.LevelA[i]);
            uint b = kind is (byte)Diesis.LevelKind.Max or (byte)Diesis.LevelKind.IMax ? LevelAt(to, _now.LevelB[i]) : 0;
            // A part that the record does not have is no index of it either.
            to[i] = old.TryGetValue((kind, a, b), out uint found) ? found : NameMatch.None;
        }
        return to;
    }

    private uint LevelAt(uint[] to, uint level) => level <= _levels ? level : to[level - _levels - 1];

    private int[] OldOwners()
    {
        var owner = new int[_record.NamePrefix.Count + 1];
        Array.Fill(owner, -1);
        for (int i = 0; i < _oldPlaces.Length; i++)
        {
            ReadOnlySpan<uint> numbers = OldNumbersOf(i, out ReadOnlySpan<NumberClass> classes);
            for (int k = 0; k < numbers.Length; k++)
                if (classes[k] == NumberClass.Introduced) owner[numbers[k]] = i;
        }
        return owner;
    }

    // ---- which declarations are the same line ----------------------------------------------

    private void CompareDeclarations(int[] oldOwner, int[] oldOf)
    {
        const int Step = 64;
        Workers.Each(_jobs, (oldOf.Length + Step - 1) / Step, part =>
        {
            var pairs = new Stack<(uint New, uint Old)>();
            for (int i = part * Step; i < Math.Min(oldOf.Length, (part + 1) * Step); i++)
            {
                oldOf[i] = -1;
                States[i] = Status.Changed;
                ReadOnlySpan<uint> numbers = NumbersOf(i + DeclarationsBefore, out ReadOnlySpan<NumberClass> classes);
                uint name = _name[NameOf(numbers, classes)];
                if (name == NameMatch.None || oldOwner[name] is not (>= 0 and var old)) continue;
                oldOf[i] = old;
                if (IsSame(i, old, numbers, classes, pairs)) States[i] = Status.Unchanged;
            }
        });
    }

    private bool IsSame(int i, int old, ReadOnlySpan<uint> numbers, ReadOnlySpan<NumberClass> classes, Stack<(uint, uint)> pairs)
    {
        if (old < DeclarationsBefore || _now.Skeleton[i] != _oldSkeleton[old]) return false;
        ReadOnlySpan<uint> oldNumbers = OldNumbersOf(old, out _);
        for (int k = 0; k < numbers.Length; k++)
        {
            bool same = classes[k] switch
            {
                NumberClass.Term => true,
                NumberClass.Plain => numbers[k] == oldNumbers[k],
                _ => _name[numbers[k]] == oldNumbers[k],
            };
            if (!same) return false;
        }

        // Both files write the terms of a declaration right before it and mostly in the same order.
        // Going along that order finds nearly all of them without a walk from the roots.
        uint n = PlaceAfter(i + DeclarationsBefore - 1).Terms, end = _now.Declarations[i].Terms;
        uint o = old == 0 ? 0 : _oldPlaces[old - 1].Terms, oldEnd = _oldPlaces[old].Terms;
        for (; n < end && o < oldEnd; n++)
            for (uint skip = 0; skip < 4 && o + skip < oldEnd; skip++)
                if (Same(n, o + skip, pairs))
                {
                    o += skip + 1;
                    break;
                }

        for (int k = 0; k < numbers.Length; k++)
            if (classes[k] == NumberClass.Term && !Same(numbers[k], oldNumbers[k], pairs)) return false;
        return true;
    }

    private bool? Known(uint now, uint old)
    {
        if (now < _terms) return now == old;
        uint found = Volatile.Read(ref _same[now - _terms]);
        if (found != 0) return found == old + 1;
        return old < _terms ? false : null;
    }

    /// <summary>Whether a term of the new export is made as one of the record is.</summary>
    private bool Same(uint now, uint old, Stack<(uint New, uint Old)> pairs)
    {
        if (Known(now, old) is { } known) return known;
        pairs.Clear();
        pairs.Push((now, old));
        while (pairs.TryPeek(out (uint New, uint Old) pair))
        {
            if (Known(pair.New, pair.Old) is { } decided)
            {
                if (!decided) return false;
                pairs.Pop();
                continue;
            }
            bool? parts = SameParts(pair.New - _terms, pair.Old - _terms, pairs);
            if (parts == false) return false;
            if (parts is null) continue;
            Volatile.Write(ref _same[pair.New - _terms], pair.Old + 1);
            pairs.Pop();
        }
        return true;
    }

    // Null when a part has to be looked at first, which is then on the stack.
    private bool? SameParts(uint n, uint o, Stack<(uint, uint)> pairs)
    {
        var kind = (TermKind)(_now.TermKind[n] & TermKinds.Mask);
        if (kind != (TermKind)(_oldKind[o] & TermKinds.Mask)) return false;
        uint a = _now.TermA[n], b = _now.TermB[n], oldA = _oldA[o], oldB = _oldB[o];
        switch (kind)
        {
            case TermKind.BVar:
                return a == oldA;
            case TermKind.Sort:
                return LevelAt(_level, a) == oldA;
            case TermKind.App or TermKind.Lam or TermKind.Forall:
                return Both(Part(a, oldA, pairs), Part(b, oldB, pairs));
            case TermKind.Const:
            {
                if (_name[a] != oldA) return false;
                uint count = FurtherAt(b);
                if (count != OldFurtherAt(oldB)) return false;
                for (uint i = 1; i <= count; i++)
                    if (LevelAt(_level, FurtherAt(b + i)) != OldFurtherAt(oldB + i)) return false;
                return true;
            }
            case TermKind.Let:
                return Both(Part(a, oldA, pairs),
                    Both(Part(FurtherAt(b), OldFurtherAt(oldB), pairs), Part(FurtherAt(b + 1), OldFurtherAt(oldB + 1), pairs)));
            case TermKind.Proj:
                return _name[a] == oldA && FurtherAt(b) == OldFurtherAt(oldB)
                    ? Part(FurtherAt(b + 1), OldFurtherAt(oldB + 1), pairs) : false;
            case TermKind.NatLit or TermKind.StrLit:
            {
                uint bytes = FurtherAt(b);
                if (bytes != OldFurtherAt(oldB)) return false;
                for (uint i = 1; i <= (bytes + 3) / 4; i++)
                    if (FurtherAt(b + i) != OldFurtherAt(oldB + i)) return false;
                return true;
            }
            default:
                return false;
        }
    }

    private uint OldFurtherAt(uint at) => _oldFurther[at - _now.Start.Further];

    private bool? Part(uint now, uint old, Stack<(uint, uint)> pairs)
    {
        bool? known = Known(now, old);
        if (known is null) pairs.Push((now, old));
        return known;
    }

    private static bool? Both(bool? a, bool? b) => a == false || b == false ? false : a is null || b is null ? null : true;

    // ---- what rests on something that changed ----------------------------------------------

    private const byte Rests = 1, Brackets = 2;

    private void FollowConstants(int[] oldOwner, int[] oldOf)
    {
        KnownNames = Changed.KnownNames.After(_record.KnownNames, _name, NewNames);
        var known = new Dictionary<uint, int>();
        var marks = new byte[_now.TermKind.Length];
        UInt128 before = 0;
        bool otherKernel = false;
        for (int which = 0; which < KnownNames.Length; which++)
        {
            uint id = KnownNames[which];
            if (id == 0) continue;
            known.Add(id, which);
            if (Owner[id] < 0) continue;
            before |= UInt128.One << which;
            KnownByName.Add(Owner[id]);
        }
        (int Declaration, UInt128 After)[] oldKnown = KnownInRecord(oldOwner);

        uint n = _now.Start.Terms - _terms;
        for (int i = 0; i < States.Length; i++)
        {
            int declaration = i + DeclarationsBefore;
            uint begin = n, end = _now.Declarations[i].Terms - _terms;
            ReadOnlySpan<uint> numbers = NumbersOf(declaration, out ReadOnlySpan<NumberClass> classes);
            for (int k = 0; k < numbers.Length; k++)
            {
                if (classes[k] != NumberClass.Introduced) continue;
                if (Owner[numbers[k]] != -1) throw new NotCoveredException("the export declares a constant twice");
                Owner[numbers[k]] = declaration;
            }

            // The names it introduces count as unchanged at first.
            for (; n < end; n++) marks[n] = MarkOf(n, marks);
            Status status = States[i];
            if (status == Status.Unchanged)
            {
                byte mark = 0;
                for (int k = 0; k < numbers.Length; k++)
                    if (classes[k] == NumberClass.Term && numbers[k] >= _terms) mark |= marks[numbers[k] - _terms];
                if ((mark & Rests) != 0 || ((mark & Brackets) != 0 && KindOf(declaration) == "inductive")
                    || otherKernel || KnownAt(oldKnown, oldOf[i]) != before)
                    status = States[i] = Status.Affected;
            }

            if (status != Status.Unchanged)
            {
                if (status == Status.Changed) ChangedCount++;
                else AffectedCount++;
                for (n = begin; n < end; n++) marks[n] = MarkOf(n, marks);
            }

            for (int k = 0; k < numbers.Length; k++)
            {
                if (classes[k] != NumberClass.Introduced || !known.TryGetValue(numbers[k], out int which)) continue;
                // Whatever comes after it is checked by a kernel that computes with another constant.
                otherKernel |= status != Status.Unchanged;
                before |= UInt128.One << which;
                KnownByName.Add(declaration);
            }
        }
    }

    private byte MarkOf(uint n, byte[] marks)
    {
        byte Of(uint term) => term < _terms ? (byte)0 : marks[term - _terms];
        byte whole = _now.TermKind[n];
        uint a = _now.TermA[n], b = _now.TermB[n];
        switch ((TermKind)(whole & TermKinds.Mask))
        {
            case TermKind.App:
                return (byte)(Of(a) | Of(b));
            case TermKind.Lam or TermKind.Forall:
            {
                // Terms that are not the same as any of the record's belong to declarations that are checked.
                uint same = _same[n];
                bool brackets = same != 0 && _oldKind[same - 1 - _terms] != whole;
                return (byte)(Of(a) | Of(b) | (brackets ? Brackets : 0));
            }
            case TermKind.Const:
                return RestsOn(a);
            case TermKind.Let:
                return (byte)(Of(a) | Of(FurtherAt(b)) | Of(FurtherAt(b + 1)));
            case TermKind.Proj:
                return (byte)(RestsOn(a) | Of(FurtherAt(b + 1)));
            default:
                return 0;
        }
    }

    // A constant that is not declared yet counts as changed. The record has no such case.
    private byte RestsOn(uint name)
    {
        int owner = Owner[name];
        if (owner < 0) EveryConstantDeclared = false;
        return owner >= 0 && (owner < DeclarationsBefore || States[owner - DeclarationsBefore] == Status.Unchanged) ? (byte)0 : Rests;
    }

    /// <summary>Those of the constants the kernel finds by name that are there when the record's declaration is checked.</summary>
    private static UInt128 KnownAt((int Declaration, UInt128 After)[] known, int declaration)
    {
        for (int i = known.Length - 1; i >= 0; i--)
            if (known[i].Declaration < declaration) return known[i].After;
        return 0;
    }

    private (int, UInt128)[] KnownInRecord(int[] owner)
    {
        uint[] ids = _record.KnownNames;
        var at = new List<(int Declaration, UInt128 After)>();
        for (int i = 0; i < ids.Length; i++)
            if (ids[i] != 0 && owner[ids[i]] >= 0) at.Add((owner[ids[i]], UInt128.One << i));
        at.Sort((x, y) => x.Declaration.CompareTo(y.Declaration));
        for (int i = 1; i < at.Count; i++) at[i] = (at[i].Declaration, at[i].After | at[i - 1].After);
        return [.. at];
    }
}
