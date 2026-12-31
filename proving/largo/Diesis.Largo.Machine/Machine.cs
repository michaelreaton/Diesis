// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>Checks declarations with con-leche's check, which stands in <see cref="CheckedProgram"/> as numbers, and holds the environment of those that it has accepted.</summary>
/// <remarks>A declaration is a tree. Trees are made of numbers and of other trees, and an <see cref="int"/> stands for each. The machine takes no <see cref="int"/> that it has not given.
/// What does not fit is refused with an exception. Do not use a machine any more in which a call has thrown, except to look at it.</remarks>
public sealed class Machine
{
    private readonly Runner _runner = new(CheckedProgram.Code(), CheckedProgram.Starts(), CheckedProgram.Counts(), CheckedProgram.Remembered(), CheckedProgram.Constants());
    /// <summary>The trees that the machine has given.</summary>
    private readonly ValueSet _given = new();
    private int _environment;
    /// <summary>Zero as long as there are none.</summary>
    private int _pins;
    /// <summary>The declarations that <see cref="DeclareAnswered"/> has accepted. The environment has all that they say.</summary>
    private readonly ValueSet _adopted = new();

    private Machine()
    {
        int none = _runner.Tree(0, []);
        _environment = _runner.Tree2(0, none, none);
        _runner.Index(none);
    }

    /// <summary>A machine that has accepted nothing.</summary>
    public static Machine Checked() => new();

    // Making values.

    public int Number(BigInteger number) => Give(_runner.Number(number));

    public int Tree(int tag, int[] branches)
    {
        int[] taken = new int[branches.Length];
        for (int i = 0; i < branches.Length; i++) taken[i] = Take(branches[i]);
        return Give(_runner.Tree(tag, taken));
    }

    public int Tree1(int tag, int first) => Give(_runner.Tree1(tag, Take(first)));
    public int Tree2(int tag, int first, int second) => Give(_runner.Tree2(tag, Take(first), Take(second)));

    /// <summary>Notes that a value was given. A small number is its own proof.</summary>
    private int Give(int value)
    {
        if (value >= 0) _given.Add(value);
        return value;
    }

    /// <summary>The value itself, if the machine has given it.</summary>
    internal int Take(int value)
    {
        if (value < 0 ? ~value >= TreeTable.SmallLimit : !_given.Has(value)) throw new ArgumentException("This is no value of the machine.", nameof(value));
        return value;
    }

    // Looking at values.

    public bool IsNumber(int value) => _runner.IsNumber(value);
    public BigInteger GetNumber(int value) => _runner.GetNumber(value);
    public int Tag(int value) => _runner.Tag(value);
    public int Branches(int value) => _runner.Branches(value);
    public int Branch(int value, int branch) => _runner.Branch(value, branch);
    /// <summary>Whether two values are the same.</summary>
    internal bool AreSame(int one, int other) => _runner.AreSame(one, other);
    /// <summary>A part of a value that the machine has given. It gives the part, too.</summary>
    public int Part(int value, int place)
    {
        int whole = Take(value);
        if (_runner.IsNumber(whole) || (uint)place >= (uint)_runner.Branches(whole)) throw new ArgumentException("This value has no such part.", nameof(place));
        return Give(_runner.Branch(whole, place));
    }

    /// <summary>What is declared.</summary>
    internal int Environment() => _environment;
    public int GiveEnvironment() => Give(_environment);
    /// <summary>Whether this value is a number, and this one.</summary>
    internal bool IsNumber(int value, BigInteger number) => _runner.IsNumber(value) && _runner.GetNumber(value) == number;
    /// <summary>Whether this value is a tree with this tag and so many branches, and the first three are these.</summary>
    internal bool IsTree(int value, int tag, int branches, int first, int second, int third)
    {
        if (_runner.IsNumber(value) || _runner.Tag(value) != tag || _runner.Branches(value) != branches) return false;
        if (branches > 0 && _runner.Branch(value, 0) != first) return false;
        if (branches > 1 && _runner.Branch(value, 1) != second) return false;
        return branches <= 2 || _runner.Branch(value, 2) == third;
    }

    /// <summary>How many cells the values take.</summary>
    public int Cells() => _runner.End();
    /// <summary>How many answers of functions are remembered.</summary>
    public int Answers() => _runner.Answers();
    /// <summary>After an exception: whether the check has come to a place where no rule says that it gives anything.</summary>
    public bool HasNoRule() => _runner.HasNoRule();
    /// <summary>After an exception: a value of the function that has thrown.</summary>
    public int ValueAtWork(int place) => _runner.ValueAtWork(place);

    // Checking.

    /// <summary>Forgets what functions have given. That changes no answer, only the time and the memory that the next ones take.</summary>
    public void Forget() => _runner.Forget();

    /// <summary>The values that some checks compare with. They can be given once, before the first declaration.</summary>
    public void UsePins(int pins)
    {
        if (_pins != 0) throw new InvalidOperationException("There are pins already.");
        int[] values = [Take(pins)];
        int answer = _runner.Run(1, values);
        if (_runner.Tag(answer) != 1) throw new InvalidOperationException("These are no pins.");
        _pins = _runner.Branch(answer, 0);
    }

    /// <summary>Checks a declaration and adds it to the environment if the check accepts it.</summary>
    /// <returns>Zero, or the reason why the check does not accept it.</returns>
    public int Declare(int declaration)
    {
        if (_pins == 0) throw new InvalidOperationException("There are no pins.");
        int[] values = [_pins, _environment, Take(declaration)];
        int answer = _runner.Run(0, values);
        if (_runner.Tag(answer) != 1) return _runner.Branch(answer, 0);
        Accept(_runner.Branch(answer, 0));
        return 0;
    }

    /// <summary>Checks what is left of a declaration and adds it to the environment. The questions about types are answered already, and the type and the value are known to fit: see <c>Rules.Fit</c>.</summary>
    /// <param name="level">The type of <paramref name="type"/> is this sort.</param>
    /// <returns>Whether the check accepts it. If it does not, nothing has changed.</returns>
    internal bool DeclareAnswered(int declaration, int type, int level, int value)
    {
        if (_pins == 0) throw new InvalidOperationException("There are no pins.");
        int[] values = [_environment, declaration, type, level, value];
        int answer = _runner.Run(3, values);
        if (_runner.Tag(answer) != 1) return false;
        Accept(_runner.Branch(answer, 0));
        _adopted.Add(declaration);
        return true;
    }

    private void Accept(int environment)
    {
        _environment = environment;
        _runner.Index(_runner.Branch(environment, 0));
    }

    /// <summary>What a checker has to know of a name. Zero is nothing. It throws if the value is no name.</summary>
    internal int NameNumber(int name)
    {
        int[] values = [_environment, name];
        int answer = _runner.Run(4, values);
        if (_runner.Tag(answer) != 1) throw new InvalidOperationException("This is no name.");
        return (int)_runner.GetNumber(_runner.Branch(answer, 0));
    }

    /// <summary>Whether the first field of the first field of a text is this list of bytes. Both are values of terms.</summary>
    internal bool Opens(int field, int list)
    {
        int[] values = [_environment, field, list];
        return _runner.Tag(_runner.Run(5, values)) == 1;
    }

    /// <summary>Whether the environment has all that this declaration says.</summary>
    public bool Stores(int declaration)
    {
        int taken = Take(declaration);
        if (taken >= 0 && _adopted.Has(taken)) return true;
        int[] values = [_environment, taken];
        return _runner.Tag(_runner.Run(2, values)) == 1;
    }

    /// <summary>Throws if one of these declarations is not stored.</summary>
    internal void RequireStored(int[] declarations)
    {
        for (int i = 0; i < declarations.Length; i++)
        {
            if (!Stores(declarations[i])) throw new InvalidOperationException("A declaration is not stored.");
        }
    }
}
