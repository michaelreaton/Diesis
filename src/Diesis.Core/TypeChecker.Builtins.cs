// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis;

/// <summary>
/// Admission of the built-ins: the constants the kernel computes with or relies on by name.
/// </summary>
/// <remarks>
/// <para>
/// A numeric literal has type <c>Nat</c>, <c>Nat.add 2 2</c> reduces to <c>4</c> without
/// unfolding <c>Nat.add</c>, a string literal stands for <c>String.ofList</c> applied to its
/// characters, and a recursor's binder types are stripped of <c>optParam</c> and its relatives.
/// Each of these is sound only for the declaration Lean's core library gives the name. A file
/// may give the name any declaration it likes, so nothing is trusted because of its name: a
/// reserved name enters the environment only after its declaration has been checked to be the
/// built-in, and until then the kernel computes with it as with any other constant, which is
/// not at all for a literal.
/// </para>
/// <para>
/// The checks follow Lean4Lean's primitive validation (<c>Lean4Lean/Primitive.lean</c>,
/// <c>checkInductive</c> and <c>checkDef</c>, written against Lean 4.36): an inductive built-in
/// must have exactly its shape and constructors, and a function must satisfy, by definitional
/// equality against the value given, the defining equations the kernel's arithmetic assumes.
/// Lean's own C++ kernel performs none of this; see <c>docs/kernel-spec.md</c>.
/// </para>
/// </remarks>
internal sealed partial class TypeChecker
{
    /// <summary>The built-ins, each trusted only once its declaration has passed its check.</summary>
    internal enum Builtin : byte
    {
        Nat, Bool,
        NatPred, NatAdd, NatSub, NatMul, NatPow, NatBeq, NatBle,
        NatDiv, NatMod, NatGcd, NatBitwise, NatLand, NatLor, NatXor, NatShiftLeft, NatShiftRight,
        CharOfNat, StringOfList,
        OptParam, AutoParam, OutParam, SemiOutParam,
    }

    private const int BuiltinCount = (int)Builtin.SemiOutParam + 1;

    private BuiltinNames? _builtinNames;

    /// <summary>Every reserved name, with the built-in it belongs to. Constructors map to their type.</summary>
    private readonly Dictionary<int, Builtin> _reservedNames;

    private readonly bool[] _validated = new bool[BuiltinCount];

    /// <summary>
    /// For each built-in, <see cref="Env.NextOrder"/> when it was admitted: a declaration sees
    /// the built-in as trusted exactly when its own order is this or greater. <c>int.MaxValue</c>
    /// for one not admitted. Written with <see cref="_validated"/>; a fork reads its parent's
    /// to give each declaration it checks the built-ins of that declaration's place in the file.
    /// </summary>
    private int[] _validatedAt = NeverValidated();
    private int _reservedMaxRaw = -1;
    private uint _currentBuiltinsMask;

    private static int[] NeverValidated()
    {
        int[] at = new int[BuiltinCount];
        Array.Fill(at, int.MaxValue);
        return at;
    }

    /// <summary>
    /// Reserves the built-ins' names. Must be called before any of them is declared.
    /// </summary>
    /// <remarks>
    /// After this, a declaration with a reserved name is admitted only if it is exactly the
    /// built-in, and the kernel computes with a built-in only once it has been admitted that way.
    /// A name left anonymous is not reserved, and the built-in it would name is never used.
    /// </remarks>
    public void ReserveBuiltins(BuiltinNames names)
    {
        ArgumentNullException.ThrowIfNull(names);
        if (_runIdle) EndRun();
        if (_builtinNames is not null)
            throw new InvalidOperationException("The built-ins have been reserved already.");
        try
        {
            ReserveAll(names);
        }
        catch
        {
            // All or none: a name that stayed behind could be joined by a second one for the same built-in, and the
            // check of one would count for both.
            _reservedNames.Clear();
            _reservedMaxRaw = -1;
            throw;
        }

        _builtinNames = names;
        RefreshTrustedBuiltins();
    }

    private void ReserveAll(BuiltinNames names)
    {
        Reserve(names.Nat, Builtin.Nat);
        Reserve(names.NatZero, Builtin.Nat);
        Reserve(names.NatSucc, Builtin.Nat);
        Reserve(names.Bool, Builtin.Bool);
        Reserve(names.BoolFalse, Builtin.Bool);
        Reserve(names.BoolTrue, Builtin.Bool);
        Reserve(names.NatPred, Builtin.NatPred);
        Reserve(names.NatAdd, Builtin.NatAdd);
        Reserve(names.NatSub, Builtin.NatSub);
        Reserve(names.NatMul, Builtin.NatMul);
        Reserve(names.NatPow, Builtin.NatPow);
        Reserve(names.NatBeq, Builtin.NatBeq);
        Reserve(names.NatBle, Builtin.NatBle);
        Reserve(names.NatDiv, Builtin.NatDiv);
        Reserve(names.NatMod, Builtin.NatMod);
        Reserve(names.NatGcd, Builtin.NatGcd);
        Reserve(names.NatBitwise, Builtin.NatBitwise);
        Reserve(names.NatLand, Builtin.NatLand);
        Reserve(names.NatLor, Builtin.NatLor);
        Reserve(names.NatXor, Builtin.NatXor);
        Reserve(names.NatShiftLeft, Builtin.NatShiftLeft);
        Reserve(names.NatShiftRight, Builtin.NatShiftRight);
        Reserve(names.CharOfNat, Builtin.CharOfNat);
        Reserve(names.StringOfList, Builtin.StringOfList);
        Reserve(names.OptParam, Builtin.OptParam);
        Reserve(names.AutoParam, Builtin.AutoParam);
        Reserve(names.OutParam, Builtin.OutParam);
        Reserve(names.SemiOutParam, Builtin.SemiOutParam);

        // A reserved name admitted before this was never checked to be the built-in.
        foreach (int reserved in _reservedNames.Keys)
            if (_env.Contains(new NameId(reserved)))
                throw new InvalidOperationException(
                    $"Name #{reserved} is a built-in's and was declared before the built-ins were reserved, so it was never checked.");
    }

    private void Reserve(NameId name, Builtin builtin)
    {
        if (name.IsAnonymous) return;
        ArgumentOutOfRangeException.ThrowIfNegative(name.Value, nameof(name));
        if (!_reservedNames.TryAdd(name.Value, builtin))
            throw new ArgumentException($"Name #{name.Value} is given to two built-ins.", nameof(name));
        if (name.Value > _reservedMaxRaw) _reservedMaxRaw = name.Value;
    }

    /// <summary>Whether <paramref name="name"/> is reserved for a built-in.</summary>
    public bool IsReservedName(NameId name)
    {
        if (_reservedMaxRaw < 0 || (name.Value >= 0 && name.Value > _reservedMaxRaw)) return false;
        return _reservedNames.ContainsKey(name.Value);
    }

    /// <summary>
    /// Whether <paramref name="name"/> is reserved and its declaration has been admitted as the
    /// built-in, so that the kernel computes with it.
    /// </summary>
    public bool IsTrustedBuiltin(NameId name)
        => _reservedNames.TryGetValue(name.Value, out Builtin b) && _validated[(int)b];

    /// <summary>How many of the built-ins have been admitted, and how many have names reserved.</summary>
    public (int Trusted, int Reserved) BuiltinCounts
    {
        get
        {
            var reserved = new HashSet<Builtin>(_reservedNames.Values);
            int trusted = 0;
            foreach (Builtin b in reserved)
                if (_validated[(int)b]) trusted++;
            return (trusted, reserved.Count);
        }
    }

    private bool Trusted(Builtin b) => _validated[(int)b];

    private void MarkValidated(Builtin b)
    {
        _validated[(int)b] = true;
        _validatedAt[(int)b] = _env.NextOrder;
        _currentBuiltinsMask |= 1u << (int)b;
        RefreshTrustedBuiltins();
        _valueChecker?.InvalidateSession();
        _directChecker?.InvalidateSession();
    }

    /// <summary>Called when a constant is withdrawn: a built-in that is withdrawn is no longer trusted.</summary>
    private void ForgetBuiltin(NameId name)
    {
        if (_reservedNames.TryGetValue(name.Value, out Builtin b) && _validated[(int)b])
        {
            _validated[(int)b] = false;
            _validatedAt[(int)b] = int.MaxValue;
            _currentBuiltinsMask &= ~(1u << (int)b);
            RefreshTrustedBuiltins();
            _valueChecker?.InvalidateSession();
            _directChecker?.InvalidateSession();
        }
    }

    /// <summary>
    /// Rebuilds what the rest of the kernel reads: the names it may compute with, each
    /// <see cref="NameId.None"/> until its built-in has been admitted.
    /// </summary>
    /// <remarks>
    /// Reduction and inference read only these, so a built-in that has not been checked is
    /// never matched: no constant has that name. The anonymous name would not do, as a file may
    /// declare a constant with it.
    /// </remarks>
    private void RefreshTrustedBuiltins()
    {
        BuiltinNames n = _builtinNames!;
        // A caller that leaves a name out leaves it anonymous.
        NameId Known(bool trusted, NameId name) => trusted && !name.IsAnonymous ? name : NameId.None;
        NameId T(Builtin b, NameId name) => Known(Trusted(b), name);

        bool nat = Trusted(Builtin.Nat);
        bool boolean = Trusted(Builtin.Bool);

        _nat = !nat ? null : new NatOps
        {
            Zero = Known(nat, n.NatZero),
            Succ = Known(nat, n.NatSucc),
            Add = T(Builtin.NatAdd, n.NatAdd),
            Sub = T(Builtin.NatSub, n.NatSub),
            Mul = T(Builtin.NatMul, n.NatMul),
            Div = T(Builtin.NatDiv, n.NatDiv),
            Mod = T(Builtin.NatMod, n.NatMod),
            Pow = T(Builtin.NatPow, n.NatPow),
            Gcd = T(Builtin.NatGcd, n.NatGcd),
            Beq = T(Builtin.NatBeq, n.NatBeq),
            Ble = T(Builtin.NatBle, n.NatBle),
            Land = T(Builtin.NatLand, n.NatLand),
            Lor = T(Builtin.NatLor, n.NatLor),
            Xor = T(Builtin.NatXor, n.NatXor),
            ShiftLeft = T(Builtin.NatShiftLeft, n.NatShiftLeft),
            ShiftRight = T(Builtin.NatShiftRight, n.NatShiftRight),
            BoolTrue = Known(boolean, n.BoolTrue),
            BoolFalse = Known(boolean, n.BoolFalse),
        };
        NatName = Known(nat, n.Nat);

        // A string literal is its characters, each a numeral, built into a string. Every piece
        // of that has to be the built-in before the literal means anything.
        bool strings = nat && Trusted(Builtin.CharOfNat) && Trusted(Builtin.StringOfList);
        // The bytes of a literal are written with four more constants. Only what was declared before
        // String.ofList counts, so what a literal means does not depend on what a file adds later.
        int ofList = strings ? _env.Find(n.StringOfList)!.Order : 0;
        NameId Bytes(NameId name) => strings && !name.IsAnonymous && _env.Find(name) is { } c && c.Order < ofList ? name : NameId.None;
        _str = !strings ? null : new StringOps
        {
            StringOfList = Known(strings, n.StringOfList),
            CharType = Known(strings, n.CharType),
            CharOfNat = Known(strings, n.CharOfNat),
            ListNil = Known(strings, n.ListNil),
            ListCons = Known(strings, n.ListCons),
            StringType = Known(strings, n.StringType),
            ByteArrayMk = Bytes(n.ByteArrayMk),
            ArrayMk = Bytes(n.ArrayMk),
            ByteType = Bytes(n.ByteType),
            UInt8OfNat = Bytes(n.UInt8OfNat),
        };
        StringName = Known(strings, n.StringType);

        TypeAnnotations = new TypeAnnotationNames
        {
            OptParam = T(Builtin.OptParam, n.OptParam),
            AutoParam = T(Builtin.AutoParam, n.AutoParam),
            OutParam = T(Builtin.OutParam, n.OutParam),
            SemiOutParam = T(Builtin.SemiOutParam, n.SemiOutParam),
        };
    }

    // ---- admission -------------------------------------------------------

    /// <summary>
    /// Checks a declaration that is not an inductive. Returns the built-in it is, to be trusted
    /// once it is in the environment, or null when its name is not reserved.
    /// </summary>
    private Builtin? CheckReservedDeclaration(
        ConstantKind kind, NameId name, NameId[] levelParams, ExprId type, ExprId? value)
    {
        if (!_reservedNames.TryGetValue(name.Value, out Builtin builtin)) return null;

        if (builtin is Builtin.Nat or Builtin.Bool)
            throw NotTheBuiltin(name, "the name belongs to an inductive type or its constructors");
        if (kind != ConstantKind.Definition || value is not { } v)
            throw NotTheBuiltin(name, $"it is a {kind}, and the built-in is a definition");

        try
        {
            CheckBuiltinDefinition(builtin, levelParams, type, v);
        }
        catch (TypeCheckException ex)
        {
            throw NotTheBuiltin(name, ex.Message);
        }

        return builtin;
    }

    /// <summary>
    /// Checks the names an inductive declaration has just admitted, from
    /// <paramref name="firstAdmitted"/> on. Returns the built-in the family is, or null when it
    /// uses no reserved name.
    /// </summary>
    private Builtin? CheckReservedFamily(InductiveDecl[] members, int firstAdmitted)
    {
        Builtin? found = null;
        NameId offending = NameId.Anonymous;
        for (int i = firstAdmitted; i < _admitted.Count; i++)
        {
            NameId admitted = _admitted[i];
            if (!_reservedNames.TryGetValue(admitted.Value, out Builtin b)) continue;
            if (b is not (Builtin.Nat or Builtin.Bool))
                throw NotTheBuiltin(admitted, "it is part of an inductive declaration, and the built-in is a definition");
            if (found is { } other && other != b)
                throw NotTheBuiltin(admitted, "one inductive declaration uses the names of two built-ins");
            found = b;
            offending = admitted;
        }

        if (found is not { } builtin) return null;

        try
        {
            CheckBuiltinInductive(builtin, members);
        }
        catch (TypeCheckException ex)
        {
            throw NotTheBuiltin(offending, ex.Message);
        }

        return builtin;
    }

    private static TypeCheckException NotTheBuiltin(NameId name, string why)
        => new($"#{name.Value} is reserved for a built-in, and this is not the declaration Lean's core library gives it: {why}.");

    private static void Require(bool holds, string what)
    {
        if (!holds) throw new TypeCheckException($"it does not satisfy {what}");
    }

    private void RequireTrusted(Builtin b, string what)
    {
        if (!Trusted(b))
            throw new TypeCheckException($"it is stated in terms of {what}, which has not been admitted as the built-in");
    }

    // ---- the inductive built-ins -----------------------------------------

    /// <summary>
    /// <c>Nat</c> and <c>Bool</c>: alone in their declaration, no universe parameters, no
    /// parameters or indices, in <c>Type</c>, and exactly Lean's constructors in Lean's order.
    /// Lean4Lean's <c>checkInductive</c>.
    /// </summary>
    private void CheckBuiltinInductive(Builtin builtin, InductiveDecl[] members)
    {
        BuiltinNames n = _builtinNames!;
        NameId typeName = builtin == Builtin.Nat ? n.Nat : n.Bool;

        Require(members.Length == 1, "being declared alone, not in a mutual block");
        InductiveDecl d = members[0];
        Require(d.Name == typeName, "naming the type itself");
        Require(d.LevelParams.Length == 0 && d.NumParams == 0 && d.NumIndices == 0,
            "having no universe parameters, parameters or indices");
        Require(IsDefEq(d.Type, _a.Sort(LevelOne)), "having type Type");
        Require(d.Ctors.Length == 2, "having two constructors");

        ExprId self = Cn(typeName);
        if (builtin == Builtin.Nat)
        {
            Require(d.Ctors[0].Name == n.NatZero && IsDefEq(d.Ctors[0].Type, self), "Nat.zero : Nat");
            Require(d.Ctors[1].Name == n.NatSucc && IsDefEq(d.Ctors[1].Type, Arrow(self, self)), "Nat.succ : Nat → Nat");
        }
        else
        {
            Require(d.Ctors[0].Name == n.BoolFalse && IsDefEq(d.Ctors[0].Type, self), "Bool.false : Bool");
            Require(d.Ctors[1].Name == n.BoolTrue && IsDefEq(d.Ctors[1].Type, self), "Bool.true : Bool");
        }
    }

    // ---- the definitions -------------------------------------------------

    private void CheckBuiltinDefinition(Builtin builtin, NameId[] levelParams, ExprId type, ExprId value)
    {
        if (builtin is Builtin.OptParam or Builtin.AutoParam or Builtin.OutParam or Builtin.SemiOutParam)
        {
            CheckAnnotation(builtin, levelParams, type, value);
            return;
        }

        Require(levelParams.Length == 0, "having no universe parameters");
        BuiltinNames n = _builtinNames!;

        switch (builtin)
        {
            case Builtin.NatPred:
            {
                RequireTrusted(Builtin.Nat, "Nat");
                Require(IsDefEq(type, Arrow(NatT, NatT)), "Nat.pred : Nat → Nat");
                Require(IsDefEq(Ap(value, Zero), Zero), "pred 0 ≡ 0");
                ExprId x = PushLocal(NatT);
                Require(IsDefEq(Ap(value, Succ(x)), x), "pred (succ x) ≡ x");
                break;
            }

            case Builtin.NatAdd:
                RequireTrusted(Builtin.Nat, "Nat");
                CheckNatRecurrence(type, value, x => x, (v, x, y) => Succ(Ap(v, x, y)),
                    "add x 0 ≡ x", "add x (succ y) ≡ succ (add x y)");
                break;

            case Builtin.NatSub:
                RequireTrusted(Builtin.NatPred, "Nat.pred");
                CheckNatRecurrence(type, value, x => x, (v, x, y) => Ap(Cn(n.NatPred), Ap(v, x, y)),
                    "sub x 0 ≡ x", "sub x (succ y) ≡ pred (sub x y)");
                break;

            case Builtin.NatMul:
                RequireTrusted(Builtin.NatAdd, "Nat.add");
                CheckNatRecurrence(type, value, _ => Zero, (v, x, y) => Ap(Cn(n.NatAdd), Ap(v, x, y), x),
                    "mul x 0 ≡ 0", "mul x (succ y) ≡ add (mul x y) x");
                break;

            case Builtin.NatPow:
                RequireTrusted(Builtin.NatMul, "Nat.mul");
                CheckNatRecurrence(type, value, _ => One, (v, x, y) => Ap(Cn(n.NatMul), Ap(v, x, y), x),
                    "pow x 0 ≡ 1", "pow x (succ y) ≡ mul (pow x y) x");
                break;

            case Builtin.NatShiftLeft:
                RequireTrusted(Builtin.NatMul, "Nat.mul");
                CheckNatRecurrence(type, value, x => x, (v, x, y) => Ap(v, Ap(Cn(n.NatMul), Two, x), y),
                    "shiftLeft x 0 ≡ x", "shiftLeft x (succ y) ≡ shiftLeft (mul 2 x) y");
                break;

            case Builtin.NatShiftRight:
                RequireTrusted(Builtin.NatDiv, "Nat.div");
                CheckNatRecurrence(type, value, x => x, (v, x, y) => Ap(Cn(n.NatDiv), Ap(v, x, y), Two),
                    "shiftRight x 0 ≡ x", "shiftRight x (succ y) ≡ div (shiftRight x y) 2");
                break;

            case Builtin.NatBeq:
                CheckNatBoolCases(type, value, zeroAgainstSucc: False);
                break;

            case Builtin.NatBle:
                CheckNatBoolCases(type, value, zeroAgainstSucc: True);
                break;

            case Builtin.NatDiv:
                RequireTrusted(Builtin.NatSub, "Nat.sub");
                RequireTrusted(Builtin.NatBle, "Nat.ble");
                RequireTrusted(Builtin.Bool, "Bool");
                Require(IsDefEq(type, BinaryNat), "Nat.div : Nat → Nat → Nat");
                CheckNatFuelRecursion(value, modulus: false);
                break;

            case Builtin.NatMod:
            {
                RequireTrusted(Builtin.NatSub, "Nat.sub");
                RequireTrusted(Builtin.NatBle, "Nat.ble");
                RequireTrusted(Builtin.Bool, "Bool");
                Require(IsDefEq(type, BinaryNat), "Nat.mod : Nat → Nat → Nat");
                ExprId x = PushLocal(NatT);
                Require(IsDefEq(Ap(value, Zero, x), Zero), "mod 0 x ≡ 0");
                CheckNatFuelRecursion(value, modulus: true);
                break;
            }

            case Builtin.NatGcd:
                CheckNatGcd(type, value);
                break;

            case Builtin.NatBitwise:
                CheckNatBitwise(type, value);
                break;

            case Builtin.NatLand:
                CheckBitwiseInstance(type, value, "land", (g, x) =>
                {
                    Require(IsDefEq(Ap(g, False, x), False), "the operation's false x ≡ false");
                    Require(IsDefEq(Ap(g, True, x), x), "the operation's true x ≡ x");
                });
                break;

            case Builtin.NatLor:
                CheckBitwiseInstance(type, value, "lor", (g, x) =>
                {
                    Require(IsDefEq(Ap(g, False, x), x), "the operation's false x ≡ x");
                    Require(IsDefEq(Ap(g, True, x), True), "the operation's true x ≡ true");
                });
                break;

            case Builtin.NatXor:
                CheckBitwiseInstance(type, value, "xor", (g, _) =>
                {
                    Require(IsDefEq(Ap(g, False, False), False), "false xor false ≡ false");
                    Require(IsDefEq(Ap(g, True, False), True), "true xor false ≡ true");
                    Require(IsDefEq(Ap(g, False, True), True), "false xor true ≡ true");
                    Require(IsDefEq(Ap(g, True, True), False), "true xor true ≡ false");
                });
                break;

            case Builtin.CharOfNat:
            {
                RequireTrusted(Builtin.Nat, "Nat");
                ExprId ch = Cn(n.CharType);
                EnsureSort(ch);
                Require(IsDefEq(type, Arrow(NatT, ch)), "Char.ofNat : Nat → Char");
                break;
            }

            case Builtin.StringOfList:
            {
                ExprId ch = Cn(n.CharType);
                ExprId listChar = _a.App(_a.Const(n.ListType, [LevelArena.Zero]), ch);
                EnsureSort(ch);
                EnsureSort(listChar);
                Require(IsDefEq(Infer(_a.App(_a.Const(n.ListNil, [LevelArena.Zero]), ch)), listChar),
                    "List.nil Char : List Char");
                Require(IsDefEq(Infer(_a.App(_a.Const(n.ListCons, [LevelArena.Zero]), ch)),
                        Arrow(ch, Arrow(listChar, listChar))),
                    "List.cons Char : Char → List Char → List Char");
                Require(IsDefEq(type, Arrow(listChar, Cn(n.StringType))), "String.ofList : List Char → String");
                break;
            }

            default:
                throw new InvalidOperationException($"No check for the built-in {builtin}.");
        }
    }

    /// <summary>
    /// <c>Nat → Nat → Nat</c> by recursion on the second argument: <c>f x 0 ≡ base x</c> and
    /// <c>f x (succ y) ≡ step f x y</c>, with <c>x</c> and <c>y</c> free.
    /// </summary>
    /// <remarks>
    /// The two equations hold for every numeral by induction on the second, so the arithmetic
    /// the kernel does in place of unfolding agrees with the definition everywhere.
    /// </remarks>
    private void CheckNatRecurrence(
        ExprId type, ExprId value,
        Func<ExprId, ExprId> baseCase, Func<ExprId, ExprId, ExprId, ExprId> stepCase,
        string baseEquation, string stepEquation)
    {
        Require(IsDefEq(type, BinaryNat), "having type Nat → Nat → Nat");
        ExprId x = PushLocal(NatT);
        Require(IsDefEq(Ap(value, x, Zero), baseCase(x)), baseEquation);
        ExprId y = PushLocal(NatT);
        Require(IsDefEq(Ap(value, x, Succ(y)), stepCase(value, x, y)), stepEquation);
    }

    /// <summary>
    /// <c>Nat.beq</c> and <c>Nat.ble</c>: <c>true</c> on <c>0 0</c>, <c>false</c> on
    /// <c>(succ x) 0</c>, <c>f (succ x) (succ y) ≡ f x y</c>, and
    /// <paramref name="zeroAgainstSucc"/> on <c>0 (succ x)</c>.
    /// </summary>
    private void CheckNatBoolCases(ExprId type, ExprId value, ExprId zeroAgainstSucc)
    {
        RequireTrusted(Builtin.Nat, "Nat");
        RequireTrusted(Builtin.Bool, "Bool");
        Require(IsDefEq(type, Arrow(NatT, Arrow(NatT, BoolT))), "having type Nat → Nat → Bool");
        Require(IsDefEq(Ap(value, Zero, Zero), True), "f 0 0 ≡ true");
        ExprId x = PushLocal(NatT);
        Require(IsDefEq(Ap(value, Zero, Succ(x)), zeroAgainstSucc), "f 0 (succ x)");
        Require(IsDefEq(Ap(value, Succ(x), Zero), False), "f (succ x) 0 ≡ false");
        ExprId y = PushLocal(NatT);
        Require(IsDefEq(Ap(value, Succ(x), Succ(y)), Ap(value, x, y)), "f (succ x) (succ y) ≡ f x y");
    }

    /// <summary>
    /// <c>optParam</c>, <c>autoParam</c>, <c>outParam</c> and <c>semiOutParam</c>: one universe
    /// parameter, a type <c>Sort u</c> first, and the value is that type, whatever follows.
    /// </summary>
    /// <remarks>
    /// The kernel strips these from the head of a recursor's binder types, as Lean's
    /// <c>consume_type_annotations</c> does. Stripping is a definitional step only if
    /// <c>annotation α … ≡ α</c>; with any other body it changes the type, which is how a file
    /// that defines its own <c>autoParam</c> gets a proposition large elimination.
    /// </remarks>
    private void CheckAnnotation(Builtin builtin, NameId[] levelParams, ExprId type, ExprId value)
    {
        int arity = builtin is Builtin.OptParam or Builtin.AutoParam ? 2 : 1;
        Require(levelParams.Length == 1, "having one universe parameter");
        ExprId sortU = _a.Sort(_lv.Param(levelParams[0]));

        Require(_a.Kind(type) == ExprKind.ForallE && IsDefEq(_a.BindingDomain(type), sortU),
            "taking a type in Sort u first");
        ExprId alpha = PushLocal(sortU);
        ExprId rest = Subst.Instantiate1(_a, _a.BindingBody(type), alpha);
        ExprId applied = _a.App(value, alpha);

        if (arity == 2)
        {
            rest = Whnf(rest);
            Require(_a.Kind(rest) == ExprKind.ForallE, "taking a second argument");
            ExprId second = PushLocal(_a.BindingDomain(rest));
            rest = Subst.Instantiate1(_a, _a.BindingBody(rest), second);
            applied = _a.App(applied, second);
        }

        Require(IsDefEq(rest, sortU), "returning a type in Sort u");
        Require(IsDefEq(applied, alpha), "annotation α … ≡ α");
    }

    // ---- conditions ------------------------------------------------------
    //
    // `Nat.div`, `Nat.mod`, `Nat.gcd` and `Nat.bitwise` branch on decisions, and their
    // equations below are stated with `ite` and `dite` on the same decisions. Those constants are
    // not trusted: these checks pin down which branch each conditional takes on each decision,
    // which is all evaluation on numerals ever asks of them, so the equations mean what they
    // say. Lean4Lean's `Condition`, stated so that it holds whatever `Decidable` is made of:
    // Lean 4.36 builds a decision as `Decidable.intro b _`, Lean 4.34 as `isTrue _` or
    // `isFalse _` chosen by `b`.

    private enum NatRelation : byte { Le, Eq }

    private ExprId RelationProp(NatRelation r, ExprId x, ExprId y)
        => r == NatRelation.Le
            ? Ap(_a.Const(_builtinNames!.LeLe, [LevelArena.Zero]), NatT, Cn(_builtinNames.InstLENat), x, y)
            : Ap(_a.Const(_builtinNames!.Eq, [LevelOne]), NatT, x, y);

    private ExprId RelationDecision(NatRelation r)
        => Cn(r == NatRelation.Le ? _builtinNames!.NatDecLe : _builtinNames!.NatDecEq);

    private ExprId RelationBool(NatRelation r)
        => Cn(r == NatRelation.Le ? _builtinNames!.NatBle : _builtinNames!.NatBeq);

    /// <summary><c>if r x y then t else e</c> at type <paramref name="alpha"/>.</summary>
    private ExprId NatIte(NatRelation r, ExprId alpha, ExprId x, ExprId y, ExprId t, ExprId e)
        => Ap(_a.Const(_builtinNames!.Ite, [LevelOne]), alpha, RelationProp(r, x, y),
            Ap(RelationDecision(r), x, y), t, e);

    /// <summary>
    /// <c>if h : r x y then t else e</c> at type <c>Nat</c>; <paramref name="t"/> and
    /// <paramref name="e"/> may mention the hypothesis as bound variable 0.
    /// </summary>
    private ExprId NatDite(NatRelation r, ExprId x, ExprId y, ExprId t, ExprId e)
    {
        ExprId p = RelationProp(r, x, y);
        return Ap(_a.Const(_builtinNames!.Dite, [LevelOne]), NatT, p, Ap(RelationDecision(r), x, y),
            _a.Lam(NameId.Anonymous, p, t), _a.Lam(NameId.Anonymous, _a.App(Cn(_builtinNames.Not), p), e));
    }

    /// <summary><c>decide (r x y)</c>, the boolean of the decision.</summary>
    private ExprId NatDecide(NatRelation r, ExprId x, ExprId y)
        => Ap(Cn(_builtinNames!.DecidableDecide), RelationProp(r, x, y), Ap(RelationDecision(r), x, y));

    private ExprId BoolProp(ExprId b) => Ap(_a.Const(_builtinNames!.Eq, [LevelOne]), BoolT, b, True);

    private ExprId BoolDecision(ExprId b) => Ap(Cn(_builtinNames!.BoolDecEq), b, True);

    /// <summary><c>if b = true then t else e</c> at type <paramref name="alpha"/>.</summary>
    private ExprId BoolIte(ExprId alpha, ExprId b, ExprId t, ExprId e)
        => Ap(_a.Const(_builtinNames!.Ite, [LevelOne]), alpha, BoolProp(b), BoolDecision(b), t, e);

    /// <summary>
    /// The decision of <c>x ≤ y</c> or <c>x = y</c> on <c>Nat</c> is decided by
    /// <c>Nat.ble x y</c> or <c>Nat.beq x y</c>: the conditionals asked for take their first
    /// branch when that boolean is true and their second when it is false, and <c>decide</c>
    /// gives back the boolean.
    /// </summary>
    /// <remarks>
    /// The decision, unfolded once, is written as a term <c>D[b]</c> in the boolean
    /// <c>b := Nat.ble x y</c>, by replacing every occurrence of that application with a fresh
    /// <c>b</c>. On numerals the boolean evaluates to <c>true</c> or <c>false</c>, so the
    /// decision of the relation is <c>D[true]</c> or <c>D[false]</c>; the conditionals are
    /// checked on those two. The branches are free functions, so the check is of which branch is
    /// taken, not of the proof it is handed: proofs are irrelevant, and a proof inside
    /// <c>D[true]</c> may mention the replaced boolean.
    /// </remarks>
    private void CheckNatCondition(NatRelation r, bool ite, bool dite, bool decide = false)
    {
        BuiltinNames n = _builtinNames!;
        RequireTrusted(r == NatRelation.Le ? Builtin.NatBle : Builtin.NatBeq, r == NatRelation.Le ? "Nat.ble" : "Nat.beq");

        ExprId x = PushLocal(NatT), y = PushLocal(NatT);
        ExprId p = RelationProp(r, x, y);
        ExprId decision = Ap(RelationDecision(r), x, y);
        ExprId boolean = Ap(RelationBool(r), x, y);

        ExprId alpha = PushLocal(_a.Sort(LevelOne));
        ExprId u = PushLocal(alpha), w = PushLocal(alpha);
        ExprId IteOn(ExprId d) => Ap(_a.Const(n.Ite, [LevelOne]), alpha, p, d, u, w);
        ExprId t = PushLocal(Arrow(p, NatT)), e = PushLocal(Arrow(_a.App(Cn(n.Not), p), NatT));
        ExprId DiteOn(ExprId d) => Ap(_a.Const(n.Dite, [LevelOne]), NatT, p, d, t, e);

        // The conditionals as the equations use them are well typed.
        if (ite) Require(IsDefEq(Infer(IteOn(decision)), alpha), "ite on the decision : α");
        if (dite) Require(IsDefEq(Infer(DiteOn(decision)), NatT), "dite on the decision : Nat");
        ExprId DecideOn(ExprId d) => Ap(Cn(n.DecidableDecide), p, d);
        if (decide) Require(IsDefEq(Infer(DecideOn(decision)), BoolT), "decide on the decision : Bool");

        Require(TryUnfoldHead(decision, out ExprId unfolded), "the decision unfolding");
        unfolded = WhnfCore(unfolded);
        ExprId b = PushLocal(BoolT);
        ExprId generalised = ReplaceSubterm(unfolded, boolean, b);
        Require(IsDefEq(ReplaceFVar(generalised, b, boolean), decision), "the decision being D[the boolean]");

        foreach (bool value in (ReadOnlySpan<bool>)[true, false])
        {
            ExprId d = ReplaceFVar(generalised, b, value ? True : False);
            if (ite)
                Require(IsDefEq(IteOn(d), value ? u : w), value
                    ? "ite on the decision of a true relation ≡ its first branch"
                    : "ite on the decision of a false relation ≡ its second branch");
            if (dite)
            {
                ExprId taken = SpineHead(Whnf(DiteOn(d)), out int args);
                Require(taken == (value ? t : e) && args == 1, value
                    ? "dite on the decision of a true relation ≡ its first branch"
                    : "dite on the decision of a false relation ≡ its second branch");
            }
            if (decide)
                Require(IsDefEq(DecideOn(d), value ? True : False), value
                    ? "decide on the decision of a true relation ≡ true"
                    : "decide on the decision of a false relation ≡ false");
        }
    }

    /// <summary>
    /// <paramref name="e"/> with every occurrence of <paramref name="target"/>, a term with free
    /// variables, replaced by <paramref name="replacement"/>.
    /// </summary>
    private ExprId ReplaceSubterm(ExprId e, ExprId target, ExprId replacement)
    {
        var done = new Dictionary<ExprId, ExprId>();
        return Replace(e);

        ExprId Replace(ExprId t)
        {
            if (_a.StructurallyEqual(t, target)) return replacement;
            if (!_a.HasFVar(t)) return t;
            if (done.TryGetValue(t, out ExprId cached)) return cached;
            ExprId result = _a.Kind(t) switch
            {
                ExprKind.App => _a.App(Replace(_a.AppFn(t)), Replace(_a.AppArg(t))),
                ExprKind.Lam => _a.Lam(NameId.Anonymous, Replace(_a.BindingDomain(t)), Replace(_a.BindingBody(t)), _a.Binder(t)),
                ExprKind.ForallE => _a.Forall(NameId.Anonymous, Replace(_a.BindingDomain(t)), Replace(_a.BindingBody(t)), _a.Binder(t)),
                ExprKind.LetE => _a.Let(NameId.Anonymous, Replace(_a.LetType(t)), Replace(_a.LetValue(t)), Replace(_a.LetBody(t))),
                ExprKind.Proj => _a.Proj(_a.ProjStruct(t), _a.ProjIndex(t), Replace(_a.ProjExpr(t))),
                _ => t,
            };
            done[t] = result;
            return result;
        }
    }

    /// <summary><c>if b = true then t else e</c> on <c>Nat</c> chooses by <c>b</c> at the two booleans.</summary>
    private void CheckBoolCondition()
    {
        ExprId decision = _a.Lam(NameId.Anonymous, BoolT, BoolDecision(_a.BVar(0)));
        Infer(decision);
        Require(IsDefEq(Infer(_a.Lam(NameId.Anonymous, BoolT, BoolProp(_a.BVar(0)))), Arrow(BoolT, PropT)),
            "(fun b => b = true) : Bool → Prop");

        ExprId natIte = _a.Lam(NameId.Anonymous, BoolT,
            Ap(_a.Const(_builtinNames!.Ite, [LevelOne]), NatT, BoolProp(_a.BVar(0)), BoolDecision(_a.BVar(0))));
        Require(IsDefEq(Infer(natIte), Arrow(BoolT, Arrow(NatT, Arrow(NatT, NatT)))),
            "if b = true then · else · : Nat → Nat → Nat");
        Require(IsDefEq(_a.App(natIte, True),
                _a.Lam(NameId.Anonymous, NatT, _a.Lam(NameId.Anonymous, NatT, _a.BVar(1)))),
            "if true = true then a else b ≡ a");
        Require(IsDefEq(_a.App(natIte, False),
                _a.Lam(NameId.Anonymous, NatT, _a.Lam(NameId.Anonymous, NatT, _a.BVar(0)))),
            "if false = true then a else b ≡ b");
    }

    // ---- recursion through fuel: Nat.div and Nat.mod ---------------------

    /// <summary>
    /// <c>Nat.div</c> and <c>Nat.mod</c> recurse through a helper that counts down a fuel
    /// argument (<c>Nat.div.go</c>, <c>Nat.modCore.go</c>). The checks are the definition's top
    /// equation into the helper, and the helper's own equation at <c>succ fuel</c>, both with
    /// every variable free. Lean4Lean's <c>checkNatFuelRec</c>.
    /// </summary>
    /// <remarks>
    /// Where Lean4Lean passes the helper a proof term built from named lemmas, this passes a
    /// hypothesis of the type the helper demands at that argument. The equations are compared
    /// up to proof irrelevance, so only the type of that argument matters, and no lemma has to
    /// be named.
    /// </remarks>
    private void CheckNatFuelRecursion(ExprId value, bool modulus)
    {
        BuiltinNames n = _builtinNames!;
        ExprId Le(ExprId x, ExprId y) => RelationProp(NatRelation.Le, x, y);

        Require(IsDefEq(Infer(Ap(_a.Const(n.LeLe, [LevelArena.Zero]), NatT, Cn(n.InstLENat))),
                Arrow(NatT, Arrow(NatT, PropT))),
            "≤ on Nat : Nat → Nat → Prop");

        ExprId go = Cn(modulus ? n.NatModCoreGo : n.NatDivGo);
        // ∀ y, 1 ≤ y → ∀ fuel x, succ x ≤ fuel → Nat
        ExprId goType = _a.Forall(NameId.Anonymous, NatT,
            _a.Forall(NameId.Anonymous, Le(One, _a.BVar(0)),
                _a.Forall(NameId.Anonymous, NatT,
                    _a.Forall(NameId.Anonymous, NatT,
                        _a.Forall(NameId.Anonymous, Le(Succ(_a.BVar(0)), _a.BVar(1)), NatT)))));
        Require(IsDefEq(Infer(go), goType), "the helper : ∀ y, 1 ≤ y → ∀ fuel x, x < fuel → Nat");

        CheckNatCondition(NatRelation.Le, ite: modulus, dite: true);

        ExprId x = PushLocal(NatT), y = PushLocal(NatT);

        // The top equation. The helper's second argument is the hypothesis `1 ≤ y` that the
        // conditional binds, bound variable 0 there.
        ExprId start = modulus ? Succ(x) : x;
        ExprId toHelper = Ap(go, y, _a.BVar(0), Succ(start), start, FuelHypothesisAtEntry(go, y, Succ(start), start));
        ExprId top = modulus
            ? NatIte(NatRelation.Le, NatT, y, start, NatDite(NatRelation.Le, One, y, toHelper, start), start)
            : NatDite(NatRelation.Le, One, y, toHelper, Zero);
        Infer(top);
        Require(IsDefEq(Ap(value, start, y), top), modulus
            ? "mod (succ x) y ≡ if y ≤ succ x then (if h : 1 ≤ y then go y h (succ (succ x)) (succ x) _ else succ x) else succ x"
            : "div x y ≡ if h : 1 ≤ y then go y h (succ x) x _ else 0");

        // The helper at `succ fuel`.
        ExprId hy = PushLocal(Le(One, y));
        ExprId fuel = PushLocal(NatT);
        ExprId h = PushLocal(Le(Succ(x), Succ(fuel)));
        ExprId rest = Ap(Cn(n.NatSub), x, y);
        ExprId recursive = Ap(go, y, hy, fuel, rest, FuelHypothesis(Ap(go, y, hy, fuel, rest)));
        ExprId step = NatDite(NatRelation.Le, y, x, modulus ? recursive : Succ(recursive), modulus ? x : Zero);
        Infer(step);
        Require(IsDefEq(Ap(go, y, hy, Succ(fuel), x, h), step), modulus
            ? "go y hy (succ fuel) x h ≡ if y ≤ x then go y hy fuel (x - y) _ else x"
            : "go y hy (succ fuel) x h ≡ if y ≤ x then succ (go y hy fuel (x - y) _) else 0");
    }

    /// <summary>A hypothesis of the type of the next argument <paramref name="partial"/> takes.</summary>
    private ExprId FuelHypothesis(ExprId partial)
    {
        ExprId remaining = Whnf(Infer(partial));
        Require(_a.Kind(remaining) == ExprKind.ForallE, "the helper taking a proof that the fuel suffices");
        return PushLocal(_a.BindingDomain(remaining));
    }

    /// <summary>
    /// The fuel hypothesis for the call the top equation makes, where the helper's second
    /// argument is a bound variable: computed at a stand-in for it, which it must not mention.
    /// </summary>
    private ExprId FuelHypothesisAtEntry(ExprId go, ExprId y, ExprId fuel, ExprId x)
    {
        ExprId standIn = PushLocal(RelationProp(NatRelation.Le, One, y));
        ExprId hypothesis = FuelHypothesis(Ap(go, y, standIn, fuel, x));
        Require(!Mentions(LocalType(_a.FVarId(hypothesis)), standIn), "the fuel bound not depending on 1 ≤ y");
        return hypothesis;
    }

    // ---- well-founded recursion: Nat.gcd and Nat.bitwise -----------------

    /// <param name="Pack">Packs the two arguments into the one the recursion is on.</param>
    /// <param name="Dom">The type of the recursive-call argument of <paramref name="F"/>, as a function of the packed argument.</param>
    /// <param name="F">The functional the fixed point is taken of.</param>
    private readonly record struct NatFixProbe(ExprId Pack, ExprId Dom, ExprId F);

    /// <summary>
    /// Certifies that <paramref name="e"/>, of two <c>Nat</c> arguments, is
    /// <c>WellFounded.Nat.fix</c> measured by its first argument, and returns the functional
    /// with what is needed to state its equations. Lean4Lean's <c>unfoldNatWellFounded</c>.
    /// </summary>
    /// <remarks>
    /// The fixed point's own definition is checked to be the fuelled recursion it should be: fuel
    /// one more than the measure, evaluated eagerly, and the helper one step of
    /// <c>Nat.rec</c> calling the functional with the recursive call as its argument. The
    /// functional's equations, which the caller probes with <see cref="ProbeNatFix"/>, then
    /// determine the function on every numeral.
    /// </remarks>
    private NatFixProbe UnfoldNatFix(ExprId e)
    {
        BuiltinNames n = _builtinNames!;
        ExprId m = PushLocal(NatT), k = PushLocal(NatT);
        ExprId applied = Ap(e, m, k);
        Infer(applied);

        ExprId e1 = WhnfCore(applied);
        Require(TryUnfoldHead(e1, out e1), "unfolding to a fixed point");
        e1 = WhnfCore(e1);
        ExprId fix = SpineHead(e1, out int fixArgs);
        Require(IsConstant(fix, n.WellFoundedNatFix) && _a.ConstLevels(fix).Length == 2 && fixArgs == 5,
            "being WellFounded.Nat.fix applied to five arguments");

        ExprId alpha, motive, measure, functional, packed;
        using (Spine s = SpineOf(e1))
        {
            alpha = s[0]; motive = s[1]; measure = s[2]; functional = s[3]; packed = s[4];
        }

        ExprId fixFn = Ap(fix, alpha, motive, measure, functional);
        ExprId packedType = Infer(packed);
        ExprId a = PushLocal(packedType);
        Require(IsDefEq(Infer(_a.App(measure, a)), NatT), "the measure being a Nat");
        Require(IsDefEq(_a.App(measure, packed), m), "the measure being the first argument");

        // fix α motive f F a ≡ go α motive f F (eager (f a + 1)) a _
        Require(TryUnfoldHead(_a.App(fixFn, a), out ExprId viaGo), "WellFounded.Nat.fix unfolding");
        viaGo = WhnfCore(viaGo);
        ExprId goHead = SpineHead(viaGo, out int goArgs);
        Require(_a.Kind(goHead) == ExprKind.Const && goArgs == 7, "the fixed point being its helper applied to seven arguments");
        ExprId fuel, fuelProof;
        using (Spine s = SpineOf(viaGo))
        {
            Require(s[0] == alpha && s[1] == motive && s[2] == measure && s[3] == functional && s[5] == a,
                "the helper receiving the fixed point's own arguments");
            fuel = s[4];
            fuelProof = s[6];
        }

        Require(_a.Kind(fuel) == ExprKind.App, "the fuel being an application");
        ExprId eager = _a.AppFn(fuel);
        Require(IsProp(Infer(fuelProof)), "the helper's last argument being a proof");
        Require(IsDefEq(_a.AppArg(fuel), Succ(_a.App(measure, a))), "the fuel being one more than the measure");

        RequireTrusted(Builtin.NatBeq, "Nat.beq");
        ExprId z = PushLocal(NatT);
        Require(IsDefEq(_a.App(eager, z), BoolIte(NatT, Ap(Cn(n.NatBeq), z, z), z, z)),
            "eager x ≡ if Nat.beq x x = true then x else x");

        // go α motive f F fuel ≡ Nat.rec _ _ step fuel, and step at succ t calls F with the
        // recursion at t.
        Require(TryUnfoldHead(goHead, out ExprId goValue), "the helper unfolding");
        var goLocals = new List<ExprId>();
        ExprId goBody = OpenLambdas(goValue, goLocals);
        Require(goLocals.Count == 5, "the helper taking five arguments");
        ExprId goFunctional = goLocals[3], t = goLocals[4];
        Require(_a.Kind(goBody) == ExprKind.App && _a.AppArg(goBody) == t, "the helper recursing on its fuel");
        ExprId natRec = _a.AppFn(goBody);
        Require(!Mentions(natRec, t), "the recursion not mentioning the fuel otherwise");

        ExprId succT = Succ(t);
        Infer(succT);
        var stepLocals = new List<ExprId>();
        ExprId stepBody = OpenLambdas(WhnfCore(_a.App(natRec, succT)), stepLocals);
        Require(stepLocals.Count == 2 && _a.Kind(stepBody) == ExprKind.App
                && _a.AppFn(stepBody) == _a.App(goFunctional, stepLocals[0]),
            "one step of the helper calling the functional");
        var callLocals = new List<ExprId>();
        ExprId callBody = OpenLambdas(_a.AppArg(stepBody), callLocals);
        Require(callLocals.Count == 2 && _a.Kind(callBody) == ExprKind.App
                && _a.AppFn(callBody) == _a.App(_a.App(natRec, t), callLocals[0]),
            "the recursive call being the helper at the fuel left");

        Require(!Mentions(functional, m) && !Mentions(functional, k), "the functional not depending on the arguments");

        // F : (a : A) → Dom a → motive a
        ExprId fType = Whnf(Infer(functional));
        Require(_a.Kind(fType) == ExprKind.ForallE && IsDefEq(packedType, _a.BindingDomain(fType)),
            "the functional taking the packed argument");
        ExprId domain = _a.BindingDomain(fType);
        ExprId at = PushLocal(domain);
        ExprId codomain = Whnf(Subst.Instantiate1(_a, _a.BindingBody(fType), at));
        Require(_a.Kind(codomain) == ExprKind.ForallE, "the functional taking the recursive call");
        ExprId dom = _a.Lam(NameId.Anonymous, domain,
            Subst.Abstract(_a, _a.BindingDomain(codomain), [_a.FVarId(at)]));
        ExprId pack = _a.Lam(NameId.Anonymous, NatT, _a.Lam(NameId.Anonymous, NatT,
            Subst.Abstract(_a, packed, [_a.FVarId(m), _a.FVarId(k)])));
        return new NatFixProbe(pack, dom, functional);
    }

    /// <summary>
    /// <c>F (pack first second) ih ≡ rhs ih</c>, where <c>ih</c> stands for the recursive call.
    /// </summary>
    private void ProbeNatFix(NatFixProbe probe, ExprId first, ExprId second, Func<ExprId, ExprId> rhs, string equation)
    {
        ExprId a = Ap(probe.Pack, first, second);
        ExprId ih = PushLocal(_a.App(probe.Dom, a));
        ExprId expected = rhs(ih);
        Infer(expected);
        Require(IsDefEq(Ap(probe.F, a, ih), expected), equation);
    }

    /// <summary>
    /// The recursive call <c>ih y _</c>, with a hypothesis of the decrease it demands in place
    /// of a proof term built from named lemmas: only its type matters, by proof irrelevance.
    /// </summary>
    private ExprId RecursiveCall(ExprId ih, ExprId y)
    {
        ExprId outer = Whnf(Infer(ih));
        Require(_a.Kind(outer) == ExprKind.ForallE, "the recursive call taking an argument");
        ExprId inner = Whnf(Subst.Instantiate1(_a, _a.BindingBody(outer), y));
        Require(_a.Kind(inner) == ExprKind.ForallE, "the recursive call taking a proof of decrease");
        return Ap(ih, y, PushLocal(_a.BindingDomain(inner)));
    }

    /// <summary>
    /// <c>Nat.gcd</c>: <c>gcd 0 n ≡ n</c> and <c>gcd (succ m) n ≡ gcd (n % succ m) (succ m)</c>,
    /// stated on the functional of its well-founded recursion. Lean4Lean's <c>checkNatGcd</c>.
    /// </summary>
    private void CheckNatGcd(ExprId type, ExprId value)
    {
        BuiltinNames n = _builtinNames!;
        RequireTrusted(Builtin.NatMod, "Nat.mod");
        RequireTrusted(Builtin.Bool, "Bool");
        Require(IsDefEq(type, BinaryNat), "Nat.gcd : Nat → Nat → Nat");
        CheckBoolCondition();
        NatFixProbe probe = UnfoldNatFix(value);

        ExprId k = PushLocal(NatT);
        ProbeNatFix(probe, Zero, k, _ => k, "gcd 0 n ≡ n");
        ExprId m = PushLocal(NatT);
        ProbeNatFix(probe, Succ(m), k,
            ih => RecursiveCall(ih, Ap(probe.Pack, Ap(Cn(n.NatMod), k, Succ(m)), Succ(m))),
            "gcd (succ m) n ≡ gcd (n % succ m) (succ m)");
    }

    /// <summary>
    /// <c>Nat.bitwise f n m</c>: the two zero cases, then one bit of each from <c>n % 2</c> and
    /// <c>m % 2</c> and the recursion on <c>n / 2</c> and <c>m / 2</c>. Lean4Lean's
    /// <c>checkNatBitwise</c>.
    /// </summary>
    private void CheckNatBitwise(ExprId type, ExprId value)
    {
        BuiltinNames n = _builtinNames!;
        RequireTrusted(Builtin.Bool, "Bool");
        RequireTrusted(Builtin.NatAdd, "Nat.add");
        RequireTrusted(Builtin.NatDiv, "Nat.div");
        RequireTrusted(Builtin.NatMod, "Nat.mod");
        ExprId operation = Arrow(BoolT, Arrow(BoolT, BoolT));
        Require(IsDefEq(type, Arrow(operation, BinaryNat)), "Nat.bitwise : (Bool → Bool → Bool) → Nat → Nat → Nat");
        CheckNatCondition(NatRelation.Eq, ite: true, dite: true, decide: true);
        CheckBoolCondition();

        ExprId f = PushLocal(operation);
        NatFixProbe probe = UnfoldNatFix(_a.App(value, f));

        ExprId x = PushLocal(NatT), y = PushLocal(NatT);
        ExprId add = Cn(n.NatAdd), div = Cn(n.NatDiv), mod = Cn(n.NatMod);
        ProbeNatFix(probe, x, y, ih =>
        {
            ExprId r = RecursiveCall(ih, Ap(probe.Pack, Ap(div, x, Two), Ap(div, y, Two)));
            ExprId b1 = NatDecide(NatRelation.Eq, Ap(mod, x, Two), One);
            ExprId b2 = NatDecide(NatRelation.Eq, Ap(mod, y, Two), One);
            ExprId twice = Ap(add, r, r);
            ExprId bits = BoolIte(NatT, Ap(f, b1, b2), Ap(add, twice, One), twice);
            ExprId yZero = NatIte(NatRelation.Eq, NatT, y, Zero, BoolIte(NatT, Ap(f, True, False), x, Zero), bits);
            return NatDite(NatRelation.Eq, x, Zero, BoolIte(NatT, Ap(f, False, True), y, Zero), yZero);
        }, "bitwise f n m ≡ if n = 0 then … else if m = 0 then … else (one bit) + 2 * bitwise f (n / 2) (m / 2)");
    }

    /// <summary>
    /// <c>Nat.land</c>, <c>Nat.lor</c> and <c>Nat.xor</c> are <c>Nat.bitwise</c> of an operation
    /// on booleans, which <paramref name="truthTable"/> pins down.
    /// </summary>
    private void CheckBitwiseInstance(ExprId type, ExprId value, string what, Action<ExprId, ExprId> truthTable)
    {
        RequireTrusted(Builtin.NatBitwise, "Nat.bitwise");
        Require(IsDefEq(type, BinaryNat), $"Nat.{what} : Nat → Nat → Nat");
        Require(_a.Kind(value) == ExprKind.App && IsConstant(_a.AppFn(value), _builtinNames!.NatBitwise)
                && _a.ConstLevels(_a.AppFn(value)).Length == 0,
            $"Nat.{what} being Nat.bitwise of an operation on booleans");
        ExprId x = PushLocal(BoolT);
        truthTable(_a.AppArg(value), x);
    }

    // ---- terms -----------------------------------------------------------

    private LevelId LevelOne => _lv.Succ(LevelArena.Zero);

    private ExprId Cn(NameId name) => _a.Const(name, ReadOnlySpan<LevelId>.Empty);

    private ExprId NatT => Cn(_builtinNames!.Nat);
    private ExprId BoolT => Cn(_builtinNames!.Bool);
    private ExprId PropT => _a.Sort(LevelArena.Zero);
    private ExprId Zero => Cn(_builtinNames!.NatZero);
    private ExprId One => Succ(Zero);
    private ExprId Two => Succ(One);
    private ExprId True => Cn(_builtinNames!.BoolTrue);
    private ExprId False => Cn(_builtinNames!.BoolFalse);
    private ExprId BinaryNat => Arrow(NatT, Arrow(NatT, NatT));
    private ExprId Succ(ExprId e) => _a.App(Cn(_builtinNames!.NatSucc), e);

    private ExprId Ap(ExprId f, ExprId a) => _a.App(f, a);
    private ExprId Ap(ExprId f, ExprId a, ExprId b) => _a.App(_a.App(f, a), b);
    private ExprId Ap(ExprId f, ExprId a, ExprId b, ExprId c) => _a.App(Ap(f, a, b), c);
    private ExprId Ap(ExprId f, ExprId a, ExprId b, ExprId c, ExprId d) => _a.App(Ap(f, a, b, c), d);
    private ExprId Ap(ExprId f, ExprId a, ExprId b, ExprId c, ExprId d, ExprId e) => _a.App(Ap(f, a, b, c, d), e);

    /// <summary><c>a → b</c> for a closed <paramref name="b"/>.</summary>
    private ExprId Arrow(ExprId a, ExprId b) => _a.Forall(NameId.Anonymous, a, Subst.Lift(_a, b, 1));

    /// <summary>Instantiates every leading lambda of <paramref name="e"/> with a new local, as Lean's <c>lambdaTelescope</c>.</summary>
    private ExprId OpenLambdas(ExprId e, List<ExprId> locals)
    {
        while (_a.Kind(e) == ExprKind.Lam)
        {
            locals.Add(PushLocal(InstantiateRev(_a.BindingDomain(e), locals)));
            e = _a.BindingBody(e);
        }

        return InstantiateRev(e, locals);
    }

    /// <summary>Whether the free variable <paramref name="local"/> occurs in <paramref name="e"/>.</summary>
    private bool Mentions(ExprId e, ExprId local)
        => _a.HasFVar(e) && Subst.Abstract(_a, e, [_a.FVarId(local)]) != e;
}
