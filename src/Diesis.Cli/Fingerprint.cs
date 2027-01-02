// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Numerics;
using System.Security.Cryptography;
using System.Text;
using System.Threading;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>A SHA-256 digest, compared and ordered as its 32 bytes.</summary>
public readonly record struct Fingerprint(ulong P0, ulong P1, ulong P2, ulong P3) : IComparable<Fingerprint>
{
    public const int Size = 32;

    public static Fingerprint FromBytes(ReadOnlySpan<byte> bytes)
    {
        if (bytes.Length != Size)
            throw new ArgumentException("A fingerprint is 32 bytes.", nameof(bytes));
        return new Fingerprint(
            BinaryPrimitives.ReadUInt64BigEndian(bytes),
            BinaryPrimitives.ReadUInt64BigEndian(bytes[8..]),
            BinaryPrimitives.ReadUInt64BigEndian(bytes[16..]),
            BinaryPrimitives.ReadUInt64BigEndian(bytes[24..]));
    }

    public static Fingerprint Of(ReadOnlySpan<byte> data)
    {
        // One hash object for each thread: making one costs more than hashing a term does. It
        // is put back only when it is ready for the next use, so none that failed is used again.
        IncrementalHash sha = _spare ?? IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        _spare = null;
        Span<byte> digest = stackalloc byte[Size];
        sha.AppendData(data);
        sha.GetHashAndReset(digest);
        _spare = sha;
        return FromBytes(digest);
    }

    [ThreadStatic]
    private static IncrementalHash? _spare;

    public void WriteTo(Span<byte> destination)
    {
        BinaryPrimitives.WriteUInt64BigEndian(destination, P0);
        BinaryPrimitives.WriteUInt64BigEndian(destination[8..], P1);
        BinaryPrimitives.WriteUInt64BigEndian(destination[16..], P2);
        BinaryPrimitives.WriteUInt64BigEndian(destination[24..], P3);
    }

    /// <summary>64 lowercase hexadecimal digits, the bytes in order.</summary>
    public string ToHex()
    {
        Span<byte> bytes = stackalloc byte[Size];
        WriteTo(bytes);
        return Convert.ToHexStringLower(bytes);
    }

    public override string ToString() => ToHex();

    /// <summary>Reads 64 hexadecimal digits, either case.</summary>
    public static bool TryParseHex(string text, out Fingerprint value)
    {
        value = default;
        if (text is null || text.Length != 2 * Size) return false;
        Span<byte> bytes = stackalloc byte[Size];
        for (int i = 0; i < Size; i++)
        {
            int hi = HexDigit(text[2 * i]), lo = HexDigit(text[2 * i + 1]);
            if (hi < 0 || lo < 0) return false;
            bytes[i] = (byte)((hi << 4) | lo);
        }
        value = FromBytes(bytes);
        return true;
    }

    private static int HexDigit(char c) => c switch
    {
        >= '0' and <= '9' => c - '0',
        >= 'a' and <= 'f' => c - 'a' + 10,
        >= 'A' and <= 'F' => c - 'A' + 10,
        _ => -1,
    };

    public int CompareTo(Fingerprint other)
    {
        int c = P0.CompareTo(other.P0);
        if (c != 0) return c;
        c = P1.CompareTo(other.P1);
        if (c != 0) return c;
        c = P2.CompareTo(other.P2);
        return c != 0 ? c : P3.CompareTo(other.P3);
    }

    public static bool operator <(Fingerprint left, Fingerprint right) => left.CompareTo(right) < 0;
    public static bool operator >(Fingerprint left, Fingerprint right) => left.CompareTo(right) > 0;
    public static bool operator <=(Fingerprint left, Fingerprint right) => left.CompareTo(right) <= 0;
    public static bool operator >=(Fingerprint left, Fingerprint right) => left.CompareTo(right) >= 0;
}

/// <summary>
/// Content fingerprints of declarations and statements, independent of an export's numbering.
/// </summary>
/// <remarks>
/// <para>
/// The definition is in <c>docs/design.md</c>, section 9; this is its only implementation.
/// Every object is hashed with SHA-256 over a byte encoding that starts with a tag naming the
/// kind of object and gives every variable-length part its length, so no two objects of
/// different kinds or shapes have the same encoding. A term's encoding contains the digests of
/// its children (a Merkle tree over the term DAG), so shared subterms are hashed once.
/// </para>
/// <para>
/// A reference to a constant is encoded as the constant's name together with the fingerprint
/// of the declaration that introduced it, so a declaration's fingerprint covers its whole
/// dependency cone. Within an inductive declaration, a reference to a member of the same
/// declaration (a type, constructor or recursor) is encoded by name only, and the declaration is
/// hashed as one unit. A reference to a name not yet admitted is encoded as unresolved; such a
/// declaration can never have been accepted and so is never in a manifest.
/// </para>
/// <para>
/// Left out, because the kernel's answer does not depend on them: binder names, binder
/// annotations, the <c>all</c> lists, the <c>nondep</c> flag of a let, and metadata. Kept, by
/// name: universe parameters. Kept: every constant's own name, kind, hints, safety and every
/// field of an inductive record.
/// </para>
/// <para>
/// Literals are typed and expanded at constants the kernel finds by name (<c>Nat</c>,
/// <c>String</c>, <c>Char</c>, <c>Char.ofNat</c>, <c>String.ofList</c>, <c>List.nil</c>,
/// <c>List.cons</c>, and from 4.38 <c>ByteArray.mk</c>,
/// <c>Array.mk</c> and <c>UInt8.ofNat</c>), whether or not the declaration mentions them. So when a declaration's
/// cone contains a natural number or string literal, its fingerprint also covers those
/// constants as the environment holds them when the declaration is checked: their fingerprints,
/// or that they are absent.
/// </para>
/// <para>
/// Not thread-safe. One instance serves one export, in file order. <see cref="AcceptedFingerprints"/>
/// uses several on one export, which share what they have hashed (<see cref="ForWorkers"/>).
/// </para>
/// </remarks>
public sealed class Fingerprinter
{
    /// <summary>The name of this definition, written into manifests and reports.</summary>
    public const string Scheme = "diesis-fingerprint-1";

    private static readonly byte[] DeclarationDomain = Encoding.ASCII.GetBytes("diesis-fingerprint-1/declaration\0");
    private static readonly byte[] StatementDomain = Encoding.ASCII.GetBytes("diesis-fingerprint-1/statement\0");

    private static readonly byte[] PositionalStatementDomain = Encoding.ASCII.GetBytes("diesis-fingerprint-2/statement\0");
    private readonly Dictionary<int, uint>? _parameterPositions;

    /// <summary>What a term's cone contains. Done marks a computed memo entry.</summary>
    [Flags]
    internal enum Cone : byte
    {
        None = 0,
        NatLiteral = 1,
        StringLiteral = 2,
        Unresolved = 4,
        SelfReference = 8,
        Done = 0x80,
        Literals = NatLiteral | StringLiteral,
    }

    private readonly ExprArena _a;
    private readonly LevelArena _lv;
    private readonly NameTable _names;

    private readonly uint _limit;
    private readonly Fingerprint[] _exprHash;
    private readonly byte[] _exprCone; // of Cone
    private readonly Dictionary<uint, (Fingerprint Hash, Cone Cone)> _local = [];

    private readonly Dictionary<int, Fingerprint> _nameHash = [];
    private readonly Dictionary<int, Fingerprint> _levelHash = [];
    private readonly Dictionary<int, (Fingerprint Declaration, Cone Cone)> _declared = [];
    private readonly HashSet<int> _self = [];

    private readonly NameId _nat;
    private readonly NameId[] _stringBuiltins;

    private byte[] _buffer = new byte[256];
    private int _length;
    private readonly Stack<ExprId> _stack = new();

    // For declarations that are not hashed in file order: the place of the declaration that
    // introduces each name, and the place that is being hashed. A name counts as declared only
    // before its use, as it does when the declarations are hashed one after the other.
    private readonly IReadOnlyDictionary<int, int>? _placeOf;
    private int _place = int.MaxValue;

    /// <param name="sparse">Set to hash a few declarations of a large file without tables the size of the file.</param>
    public Fingerprinter(ExportFile file, bool sparse = false)
    {
        ArgumentNullException.ThrowIfNull(file);
        _a = file.Exprs;
        _lv = file.Levels;
        _names = file.Names;
        _limit = sparse ? 0 : (uint)_a.Count;
        _exprHash = new Fingerprint[_limit];
        _exprCone = new byte[_limit];
        _nat = _names.FromParts("Nat");
        _stringBuiltins =
        [
            _names.FromParts("String"),
            _names.FromParts("Char"),
            _names.FromParts("Char", "ofNat"),
            _names.FromParts("String", "ofList"),
            _names.FromParts("List", "nil"),
            _names.FromParts("List", "cons"),
            // From 4.38 the bytes of a literal count, and these write them.
            .. LeanProfile.Renovated
                ? [_names.FromParts("ByteArray", "mk"), _names.FromParts("Array", "mk"), _names.FromParts("UInt8", "ofNat")]
                : Array.Empty<NameId>(),
        ];
    }

    // Reuse declaration identities and the name table only. A term or level id can
    // denote different parameter positions in two signatures, even in one export.
    // Keep those digests in this signature's sparse dictionaries (_limit is zero).
    private Fingerprinter(Fingerprinter source, NameId[] parameters)
    {
        _a = source._a;
        _lv = source._lv;
        _names = source._names;
        _nat = source._nat;
        _stringBuiltins = source._stringBuiltins;
        _declared = source._declared;
        _nameHash = source._nameHash;
        _exprHash = [];
        _exprCone = [];
        _parameterPositions = new Dictionary<int, uint>(parameters.Length);
        for (int i = 0; i < parameters.Length; i++)
            _parameterPositions.Add(parameters[i].Value, (uint)i);
    }

    private Fingerprinter(Fingerprinter first, IReadOnlyDictionary<int, int> placeOf)
    {
        _a = first._a;
        _lv = first._lv;
        _names = first._names;
        _nat = first._nat;
        _stringBuiltins = first._stringBuiltins;
        _declared = first._declared;
        _limit = first._limit;
        _exprHash = first._exprHash;
        _exprCone = first._exprCone;
        _placeOf = placeOf;
    }

    /// <summary>
    /// One instance for each of several threads. They share the digests of terms and what is
    /// recorded, so nothing may be recorded while one of them hashes.
    /// </summary>
    /// <param name="placeOf">The place in the file of the declaration that introduces each name.</param>
    internal static Fingerprinter[] ForWorkers(ExportFile file, IReadOnlyDictionary<int, int> placeOf, int workers)
    {
        var first = new Fingerprinter(file);
        var all = new Fingerprinter[workers];
        for (int w = 0; w < workers; w++) all[w] = new Fingerprinter(first, placeOf);
        return all;
    }

    /// <summary>
    /// The fingerprint of the declaration at a place of the file. Every declaration it names that
    /// is earlier in the file, and every earlier built-in, must have been recorded.
    /// </summary>
    internal (Fingerprint Declaration, Cone Literals) OfDeclarationAt(ExportedDeclaration declaration, int place)
    {
        _place = place;
        try
        {
            Fingerprint fingerprint = OfDeclaration(declaration, out Cone cone);
            return (fingerprint, cone & Cone.Literals);
        }
        finally
        {
            _place = int.MaxValue;
        }
    }

    /// <summary>The constants that a literal is typed and expanded at.</summary>
    internal IEnumerable<NameId> LiteralBuiltins => [_nat, .. _stringBuiltins];

    /// <summary>Names recorded so far.</summary>
    public int RecordedCount => _declared.Count;

    /// <summary>The distinct declaration fingerprints recorded so far.</summary>
    public IReadOnlyCollection<Fingerprint> RecordedDeclarations()
    {
        var all = new HashSet<Fingerprint>();
        foreach ((Fingerprint declaration, Cone _) in _declared.Values) all.Add(declaration);
        return all;
    }

    /// <summary>The fingerprint of the admitted declaration that introduced a name.</summary>
    public bool TryGetDeclaration(NameId name, out Fingerprint declaration)
    {
        if (_declared.TryGetValue(name.Value, out (Fingerprint Declaration, Cone Cone) entry))
        {
            declaration = entry.Declaration;
            return true;
        }
        declaration = default;
        return false;
    }

    /// <summary>What is recorded about a constant, to be handed to another table with <see cref="Assume"/>.</summary>
    internal (Fingerprint Declaration, Cone Cone)? RecordOf(NameId name)
        => _declared.TryGetValue(name.Value, out (Fingerprint Declaration, Cone Cone) entry) ? entry : null;

    /// <summary>
    /// Records a constant that another one has hashed, for a declaration of these tables that
    /// names it: the branch of a base has the names of the base under the same numbers.
    /// </summary>
    internal void Assume(NameId name, (Fingerprint Declaration, Cone Cone) record) => _declared.TryAdd(name.Value, record);

    /// <summary>
    /// The fingerprint of a declaration as it would be checked now, after every declaration
    /// recorded so far.
    /// </summary>
    public Fingerprint OfDeclaration(ExportedDeclaration declaration)
    {
        ArgumentNullException.ThrowIfNull(declaration);
        return OfDeclaration(declaration, out _);
    }

    private Fingerprint OfDeclaration(ExportedDeclaration declaration, out Cone cone)
    {
        _local.Clear();
        _self.Clear();
        if (declaration is ExportedInductive block)
            foreach (int member in MemberNames(block)) _self.Add(member);

        var parts = new List<Fingerprint>();
        cone = Cone.None;
        Fingerprint Term(ExprId e, ref Cone c)
        {
            (Fingerprint h, Cone k) = HashExpr(e);
            c |= k;
            return h;
        }

        // Children first: the encoding below holds only their digests.
        switch (declaration)
        {
            case ExportedAxiom ax:
                parts.Add(Term(ax.Type, ref cone));
                break;
            case ExportedDefinition def:
                parts.Add(Term(def.Type, ref cone));
                parts.Add(Term(def.Value, ref cone));
                break;
            case ExportedTheorem thm:
                parts.Add(Term(thm.Type, ref cone));
                parts.Add(Term(thm.Value, ref cone));
                break;
            case ExportedOpaque op:
                parts.Add(Term(op.Type, ref cone));
                parts.Add(Term(op.Value, ref cone));
                break;
            case ExportedQuot q:
                parts.Add(Term(q.Type, ref cone));
                break;
            case ExportedInductive family:
                foreach (InductiveType t in family.Types) parts.Add(Term(t.Type, ref cone));
                foreach (ConstructorInfo c in family.Ctors) parts.Add(Term(c.Type, ref cone));
                foreach (RecursorInfo r in family.Recs)
                {
                    parts.Add(Term(r.Type, ref cone));
                    foreach (RecursorRule rule in r.Rules) parts.Add(Term(rule.Rhs, ref cone));
                }
                break;
            default:
                throw new ArgumentException($"Unknown declaration kind {declaration.GetType().Name}.", nameof(declaration));
        }

        // Names are hashed before the buffer is started, because hashing one uses it.
        _length = 0;
        Put(DeclarationDomain);
        int next = 0;
        switch (declaration)
        {
            case ExportedAxiom ax:
                Header(0x41, ax.Name, ax.LevelParams);
                Put(parts[next++]);
                break;
            case ExportedDefinition def:
                Header(0x42, def.Name, def.LevelParams);
                Put(parts[next++]);
                Put(parts[next++]);
                Put((byte)def.Hints.Kind);
                PutU32(def.Hints.Height);
                Put((byte)def.Safety);
                break;
            case ExportedTheorem thm:
                Header(0x43, thm.Name, thm.LevelParams);
                Put(parts[next++]);
                Put(parts[next++]);
                break;
            case ExportedOpaque op:
                Header(0x44, op.Name, op.LevelParams);
                Put(parts[next++]);
                Put(parts[next++]);
                Put(op.IsUnsafe ? (byte)1 : (byte)0);
                break;
            case ExportedQuot q:
                Header(0x45, q.Name, q.LevelParams);
                Put((byte)q.Kind);
                Put(parts[next++]);
                break;
            case ExportedInductive family:
                Put(0x46);
                PutU32((uint)family.Types.Length);
                foreach (InductiveType t in family.Types)
                {
                    PutName(t.Name);
                    PutLevelParams(t.LevelParams);
                    Put(parts[next++]);
                    PutU32(t.NumParams);
                    PutU32(t.NumIndices);
                    PutU32(t.NumNested);
                    Put((byte)((t.IsRec ? 1 : 0) | (t.IsUnsafe ? 2 : 0) | (t.IsReflexive ? 4 : 0)));
                    if (t.Features is { } f)
                        Put((byte)((f.Impredicative ? 1 : 0) | (f.K ? 2 : 0) | (f.Projections ? 4 : 0)
                            | (f.Eta ? 8 : 0) | (f.LargeElim ? 16 : 0)));
                    PutU32((uint)t.Ctors.Length);
                    foreach (NameId c in t.Ctors) PutName(c);
                }
                PutU32((uint)family.Ctors.Length);
                foreach (ConstructorInfo c in family.Ctors)
                {
                    PutName(c.Name);
                    PutLevelParams(c.LevelParams);
                    Put(parts[next++]);
                    PutName(c.Induct);
                    PutU32(c.Cidx);
                    PutU32(c.NumParams);
                    PutU32(c.NumFields);
                    Put(c.IsUnsafe ? (byte)1 : (byte)0);
                }
                PutU32((uint)family.Recs.Length);
                foreach (RecursorInfo r in family.Recs)
                {
                    PutName(r.Name);
                    PutLevelParams(r.LevelParams);
                    Put(parts[next++]);
                    PutU32(r.NumParams);
                    PutU32(r.NumIndices);
                    PutU32(r.NumMotives);
                    PutU32(r.NumMinors);
                    Put((byte)((r.K ? 1 : 0) | (r.IsUnsafe ? 2 : 0)));
                    PutU32((uint)r.Rules.Length);
                    foreach (RecursorRule rule in r.Rules)
                    {
                        PutName(rule.Ctor);
                        PutU32(rule.NFields);
                        Put(parts[next++]);
                    }
                }
                break;
        }

        PutAmbient(cone);
        _self.Clear();
        return Fingerprint.Of(_buffer.AsSpan(0, _length));
    }

    /// <summary>
    /// Records an admitted declaration, so that later references to the names it introduces
    /// resolve to <paramref name="fingerprint"/>.
    /// </summary>
    public void Record(ExportedDeclaration declaration, Fingerprint fingerprint)
    {
        ArgumentNullException.ThrowIfNull(declaration);
        // The cone flags are recomputed from memoised digests, which costs one lookup per root.
        Record(declaration, fingerprint, ConeOf(declaration));
    }

    /// <summary>
    /// Records an admitted constant of which only the type counts, such as a theorem whose proof does not matter. The rest of its declaration may rest on
    /// constants that are not recorded, so nothing of it may show in the fingerprint of whatever names the constant: neither would be the same each time.
    /// </summary>
    public void Record(NameId name, ExprId type, Fingerprint fingerprint)
    {
        _local.Clear();
        _self.Clear();
        _declared.TryAdd(name.Value, (fingerprint, HashExpr(type).Cone & Cone.Literals));
    }

    internal void Record(ExportedDeclaration declaration, Fingerprint fingerprint, Cone cone)
    {
        if (declaration is ExportedInductive block)
        {
            foreach (int member in MemberNames(block))
                _declared.TryAdd(member, (fingerprint, cone));
        }
        else
        {
            _declared.TryAdd(declaration.Name.Value, (fingerprint, cone));
        }
    }

    /// <summary>The fingerprint of what a theorem says.</summary>
    public Fingerprint OfStatement(ExportedTheorem theorem)
    {
        ArgumentNullException.ThrowIfNull(theorem);
        return OfStatement(theorem.LevelParams, theorem.Type);
    }

    /// <summary>
    /// The fingerprint of a statement: its universe parameters and its type, with every
    /// constant it names covered by that constant's declaration fingerprint.
    /// </summary>
    internal Fingerprint OfStatement(NameId[] levelParams, ExprId type)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        _local.Clear();
        _self.Clear();
        (Fingerprint typeHash, Cone cone) = HashExpr(type);
        _length = 0;
        Put(StatementDomain);
        PutLevelParams(levelParams);
        Put(typeHash);
        PutAmbient(cone);
        return Fingerprint.Of(_buffer.AsSpan(0, _length));
    }

    /// <summary>Version 2 binds the target's universe parameters by position.</summary>
    internal Fingerprint OfPositionalStatement(NameId[] levelParams, ExprId type)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        var signature = new Fingerprinter(this, levelParams);
        (Fingerprint typeHash, Cone cone) = signature.HashExpr(type);
        signature._length = 0;
        signature.Put(PositionalStatementDomain);
        signature.PutU32((uint)levelParams.Length);
        signature.Put(typeHash);
        signature.PutAmbient(cone);
        return Fingerprint.Of(signature._buffer.AsSpan(0, signature._length));
    }

    /// <summary>Whether a term names a constant that has not been recorded.</summary>
    internal bool IsComplete(ExprId e)
    {
        _local.Clear();
        _self.Clear();
        return (HashExpr(e).Cone & Cone.Unresolved) == 0;
    }

    private Cone ConeOf(ExportedDeclaration declaration)
    {
        _local.Clear();
        _self.Clear();
        if (declaration is ExportedInductive block)
            foreach (int member in MemberNames(block)) _self.Add(member);

        Cone cone = Cone.None;
        foreach (ExprId e in TermsOf(declaration)) cone |= HashExpr(e).Cone;
        _self.Clear();
        return cone & Cone.Literals;
    }

    /// <summary>The terms a declaration's fingerprint covers.</summary>
    internal static IEnumerable<ExprId> TermsOf(ExportedDeclaration declaration)
    {
        switch (declaration)
        {
            case ExportedAxiom ax: yield return ax.Type; break;
            case ExportedDefinition def: yield return def.Type; yield return def.Value; break;
            case ExportedTheorem thm: yield return thm.Type; yield return thm.Value; break;
            case ExportedOpaque op: yield return op.Type; yield return op.Value; break;
            case ExportedQuot q: yield return q.Type; break;
            case ExportedInductive family:
                foreach (InductiveType t in family.Types) yield return t.Type;
                foreach (ConstructorInfo c in family.Ctors) yield return c.Type;
                foreach (RecursorInfo r in family.Recs)
                {
                    yield return r.Type;
                    foreach (RecursorRule rule in r.Rules) yield return rule.Rhs;
                }
                break;
        }
    }

    /// <summary>The names a declaration introduces.</summary>
    internal static IEnumerable<int> NamesOf(ExportedDeclaration declaration)
        => declaration is ExportedInductive family ? MemberNames(family) : [declaration.Name.Value];

    private static IEnumerable<int> MemberNames(ExportedInductive family)
    {
        foreach (InductiveType t in family.Types) yield return t.Name.Value;
        foreach (ConstructorInfo c in family.Ctors) yield return c.Name.Value;
        foreach (RecursorInfo r in family.Recs) yield return r.Name.Value;
    }

    // ---- ambient built-ins -----------------------------------------------------------------

    private void PutAmbient(Cone cone)
    {
        Cone literals = cone & Cone.Literals;
        Put((byte)literals);
        if (literals == Cone.None) return;
        PutBuiltin(_nat);
        if ((literals & Cone.StringLiteral) != 0)
            foreach (NameId name in _stringBuiltins) PutBuiltin(name);
    }

    private void PutBuiltin(NameId name)
    {
        Fingerprint nameHash = HashName(name);
        Put(nameHash);
        if (IsDeclared(name, out (Fingerprint Declaration, Cone Cone) entry))
        {
            Put(1);
            Put(entry.Declaration);
        }
        else
        {
            Put(0);
        }
    }

    private bool IsDeclared(NameId name, out (Fingerprint Declaration, Cone Cone) entry)
        => _declared.TryGetValue(name.Value, out entry) && (_placeOf is null || _placeOf[name.Value] < _place);

    // ---- terms ---------------------------------------------------------------------------

    private bool TryMemo(ExprId e, out Fingerprint hash, out Cone cone)
    {
        int at = ExprArena.IndexOf(e);
        if ((uint)at < _limit && (Cone)Volatile.Read(ref _exprCone[at]) is var known && (known & Cone.Done) != 0)
        {
            hash = _exprHash[at];
            cone = known & ~Cone.Done;
            return true;
        }
        if (_local.TryGetValue(e.Value, out (Fingerprint Hash, Cone Cone) entry))
        {
            hash = entry.Hash;
            cone = entry.Cone;
            return true;
        }
        hash = default;
        cone = Cone.None;
        return false;
    }

    private void Store(ExprId e, Fingerprint hash, Cone cone)
    {
        // A digest that depends on which names are resolved, or on which declaration is being
        // hashed, is kept only for the current one.
        int at = ExprArena.IndexOf(e);
        if ((uint)at < _limit && (cone & (Cone.Unresolved | Cone.SelfReference)) == 0)
        {
            // The digest before the mark that says it is there, for the other threads. Two that
            // hash the same term write the same digest.
            _exprHash[at] = hash;
            Volatile.Write(ref _exprCone[at], (byte)(cone | Cone.Done));
        }
        else
        {
            _local[e.Value] = (hash, cone);
        }
    }

    private (Fingerprint Hash, Cone Cone) HashExpr(ExprId root)
    {
        if (TryMemo(root, out Fingerprint h0, out Cone c0)) return (h0, c0);

        _stack.Clear();
        _stack.Push(root);
        while (_stack.Count > 0)
        {
            ExprId e = _stack.Peek();
            if (TryMemo(e, out _, out _))
            {
                _stack.Pop();
                continue;
            }

            bool ready = true;
            switch (_a.Kind(e))
            {
                case ExprKind.App:
                    ready &= Need(_a.AppFn(e));
                    ready &= Need(_a.AppArg(e));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    ready &= Need(_a.BindingDomain(e));
                    ready &= Need(_a.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    ready &= Need(_a.LetType(e));
                    ready &= Need(_a.LetValue(e));
                    ready &= Need(_a.LetBody(e));
                    break;
                case ExprKind.Proj:
                    ready &= Need(_a.ProjExpr(e));
                    break;
            }
            if (!ready) continue;

            _stack.Pop();
            (Fingerprint hash, Cone cone) = HashNode(e);
            Store(e, hash, cone);
        }

        TryMemo(root, out Fingerprint h, out Cone c);
        return (h, c);
    }

    private bool Need(ExprId child)
    {
        if (TryMemo(child, out _, out _)) return true;
        _stack.Push(child);
        return false;
    }

    private (Fingerprint Hash, Cone Cone) Child(ExprId e)
    {
        if (!TryMemo(e, out Fingerprint h, out Cone c))
            throw new InvalidOperationException("a subterm was hashed before its children");
        return (h, c);
    }

    private (Fingerprint Hash, Cone Cone) HashNode(ExprId e)
    {
        Cone cone = Cone.None;
        switch (_a.Kind(e))
        {
            case ExprKind.BVar:
                _length = 0;
                Put(0x01);
                PutU32(_a.BVarIndex(e));
                break;

            case ExprKind.Sort:
            {
                Fingerprint level = HashLevel(_a.SortLevel(e));
                _length = 0;
                Put(0x02);
                Put(level);
                break;
            }

            case ExprKind.Const:
            {
                NameId name = _a.ConstName(e);
                ReadOnlySpan<LevelId> levels = _a.ConstLevels(e);
                var levelHashes = new Fingerprint[levels.Length];
                for (int i = 0; i < levels.Length; i++) levelHashes[i] = HashLevel(levels[i]);
                Fingerprint nameHash = HashName(name);
                _length = 0;
                Put(0x03);
                Put(nameHash);
                cone |= PutReference(name);
                PutU32((uint)levelHashes.Length);
                foreach (Fingerprint l in levelHashes) Put(l);
                break;
            }

            case ExprKind.App:
            {
                (Fingerprint f, Cone cf) = Child(_a.AppFn(e));
                (Fingerprint x, Cone cx) = Child(_a.AppArg(e));
                cone = cf | cx;
                _length = 0;
                Put(0x04);
                Put(f);
                Put(x);
                break;
            }

            case ExprKind.Lam:
            case ExprKind.ForallE:
            {
                (Fingerprint d, Cone cd) = Child(_a.BindingDomain(e));
                (Fingerprint b, Cone cb) = Child(_a.BindingBody(e));
                cone = cd | cb;
                _length = 0;
                Put(_a.Kind(e) == ExprKind.Lam ? (byte)0x05 : (byte)0x06);
                Put(d);
                Put(b);
                break;
            }

            case ExprKind.LetE:
            {
                (Fingerprint t, Cone ct) = Child(_a.LetType(e));
                (Fingerprint v, Cone cv) = Child(_a.LetValue(e));
                (Fingerprint b, Cone cb) = Child(_a.LetBody(e));
                cone = ct | cv | cb;
                _length = 0;
                Put(_a.IsByteArrayLit(e) ? (byte)0x0C : (byte)0x07);
                Put(t);
                Put(v);
                Put(b);
                break;
            }

            case ExprKind.Lit:
            {
                LiteralValue lit = _a.Literal(e);
                _length = 0;
                if (lit.Kind == LiteralKind.Str)
                {
                    Put(0x09);
                    PutString(lit.Str!);
                    cone = Cone.StringLiteral;
                }
                else
                {
                    BigInteger value = lit.AsBigInteger();
                    int count = value.GetByteCount(isUnsigned: true);
                    Put(0x08);
                    PutU32((uint)count);
                    Reserve(count);
                    value.TryWriteBytes(_buffer.AsSpan(_length, count), out int written, isUnsigned: true, isBigEndian: false);
                    _length += written;
                    cone = Cone.NatLiteral;
                }
                break;
            }

            case ExprKind.Proj:
            {
                (Fingerprint x, Cone cx) = Child(_a.ProjExpr(e));
                NameId structName = _a.ProjStruct(e);
                Fingerprint nameHash = HashName(structName);
                cone = cx;
                _length = 0;
                Put(0x0A);
                Put(nameHash);
                cone |= PutReference(structName);
                PutU32(_a.ProjIndex(e));
                Put(x);
                break;
            }

            default:
                // Free variables and metavariables are never in an export. Hashed so the
                // walk is total, and marked so the result is never taken for a checked term.
                _length = 0;
                Put(0x0B);
                Put((byte)_a.Kind(e));
                PutU32(e.Value);
                cone = Cone.Unresolved;
                break;
        }

        return (Fingerprint.Of(_buffer.AsSpan(0, _length)), cone);
    }

    /// <summary>The reference part of a constant or projection: resolved, the current declaration, or unknown.</summary>
    private Cone PutReference(NameId name)
    {
        if (_self.Contains(name.Value))
        {
            Put(1);
            return Cone.SelfReference;
        }
        if (IsDeclared(name, out (Fingerprint Declaration, Cone Cone) entry))
        {
            Put(0);
            Put(entry.Declaration);
            return entry.Cone & Cone.Literals;
        }
        Put(2);
        return Cone.Unresolved;
    }

    // ---- levels and names ----------------------------------------------------------------

    private Fingerprint HashLevel(LevelId root)
    {
        if (_levelHash.TryGetValue(root.Value, out Fingerprint done)) return done;

        // Levels are shallow in practice but not bounded, so this does not recurse either.
        var stack = new Stack<LevelId>();
        stack.Push(root);
        while (stack.Count > 0)
        {
            LevelId l = stack.Peek();
            if (_levelHash.ContainsKey(l.Value)) { stack.Pop(); continue; }
            LevelKind kind = _lv.Kind(l);
            if (kind is LevelKind.Succ or LevelKind.Max or LevelKind.IMax)
            {
                bool ready = true;
                LevelId a = _lv.ChildA(l);
                if (!_levelHash.ContainsKey(a.Value)) { stack.Push(a); ready = false; }
                if (kind != LevelKind.Succ)
                {
                    LevelId b = _lv.ChildB(l);
                    if (!_levelHash.ContainsKey(b.Value)) { stack.Push(b); ready = false; }
                }
                if (!ready) continue;
            }

            stack.Pop();
            _length = 0;
            switch (kind)
            {
                case LevelKind.Zero: Put(0x21); break;
                case LevelKind.Succ: Put(0x22); Put(_levelHash[_lv.ChildA(l).Value]); break;
                case LevelKind.Max: Put(0x23); Put(_levelHash[_lv.ChildA(l).Value]); Put(_levelHash[_lv.ChildB(l).Value]); break;
                case LevelKind.IMax: Put(0x24); Put(_levelHash[_lv.ChildA(l).Value]); Put(_levelHash[_lv.ChildB(l).Value]); break;
                case LevelKind.Param:
                    NameId name = _lv.ParamName(l);
                    if (_parameterPositions is null)
                    {
                        Put(0x25);
                        PutName(name);
                    }
                    else
                    {
                        Put(0x27);
                        PutU32(_parameterPositions[name.Value]);
                    }
                    break;
                default: Put(0x26); PutU32((uint)_lv.MVarId(l)); break;
            }
            _levelHash[l.Value] = Fingerprint.Of(_buffer.AsSpan(0, _length));
        }
        return _levelHash[root.Value];
    }

    private Fingerprint HashName(NameId root)
    {
        if (_nameHash.TryGetValue(root.Value, out Fingerprint done)) return done;

        var chain = new Stack<NameId>();
        NameId n = root;
        while (!_nameHash.ContainsKey(n.Value))
        {
            chain.Push(n);
            if (!_names.TryDecompose(n, out NameId prefix, out _, out _)) break;
            n = prefix;
        }

        // A buffer of its own, because a name can be hashed while a term's encoding is built.
        byte[] prefixBytes = new byte[Fingerprint.Size];
        byte[] word = new byte[8];
        var buffer = new List<byte>(64);
        while (chain.Count > 0)
        {
            NameId id = chain.Pop();
            buffer.Clear();
            if (!_names.TryDecompose(id, out NameId prefix, out string? str, out long num))
            {
                buffer.Add(0x31);
            }
            else
            {
                _nameHash[prefix.Value].WriteTo(prefixBytes);
                if (str is not null)
                {
                    byte[] utf8 = StrictUtf8.GetBytes(str);
                    BinaryPrimitives.WriteUInt32LittleEndian(word, (uint)utf8.Length);
                    buffer.Add(0x32);
                    buffer.AddRange(prefixBytes);
                    buffer.AddRange(word.AsSpan(0, 4));
                    buffer.AddRange(utf8);
                }
                else if (_names.TryGetLargeNumber(id, out string digits))
                {
                    // 2^63 or more: a tag of its own, because the length of the number varies.
                    BinaryPrimitives.WriteUInt32LittleEndian(word, (uint)digits.Length);
                    buffer.Add(0x34);
                    buffer.AddRange(prefixBytes);
                    buffer.AddRange(word.AsSpan(0, 4));
                    buffer.AddRange(Encoding.ASCII.GetBytes(digits));
                }
                else
                {
                    BinaryPrimitives.WriteInt64LittleEndian(word, num);
                    buffer.Add(0x33);
                    buffer.AddRange(prefixBytes);
                    buffer.AddRange(word);
                }
            }
            _nameHash[id.Value] = Fingerprint.Of(buffer.ToArray());
        }
        return _nameHash[root.Value];
    }

    // ---- encoding buffer -----------------------------------------------------------------

    private void Header(byte tag, NameId name, NameId[] levelParams)
    {
        Put(tag);
        PutName(name);
        PutLevelParams(levelParams);
    }

    private void PutName(NameId name) => Put(HashName(name));

    private void PutLevelParams(NameId[] levelParams)
    {
        PutU32((uint)levelParams.Length);
        foreach (NameId p in levelParams) PutName(p);
    }

    private void Reserve(int more)
    {
        if (_length + more <= _buffer.Length) return;
        int size = Math.Max(_buffer.Length * 2, _length + more);
        Array.Resize(ref _buffer, size);
    }

    private void Put(byte b)
    {
        Reserve(1);
        _buffer[_length++] = b;
    }

    private void Put(ReadOnlySpan<byte> bytes)
    {
        Reserve(bytes.Length);
        bytes.CopyTo(_buffer.AsSpan(_length));
        _length += bytes.Length;
    }

    private void Put(Fingerprint f)
    {
        Reserve(Fingerprint.Size);
        f.WriteTo(_buffer.AsSpan(_length, Fingerprint.Size));
        _length += Fingerprint.Size;
    }

    private void PutU32(uint v)
    {
        Reserve(4);
        BinaryPrimitives.WriteUInt32LittleEndian(_buffer.AsSpan(_length), v);
        _length += 4;
    }

    private void PutString(string s)
    {
        int count = StrictUtf8.GetByteCount(s);
        PutU32((uint)count);
        Reserve(count);
        _length += StrictUtf8.GetBytes(s, _buffer.AsSpan(_length));
    }

    /// <summary>
    /// UTF-8 that throws on an unpaired surrogate instead of writing U+FFFD, so two different
    /// strings never share an encoding. The reader yields only well-formed text; this keeps
    /// the encoding injective should that ever change.
    /// </summary>
    private static readonly UTF8Encoding StrictUtf8 = new(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: true);
}
