// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples.Memory;

/// <summary>Where the methods of <see cref="Unfinished"/> put the address of a character, so that other code finds it.</summary>
internal static unsafe class KeptLetter
{
    public static char* At;
    public static OfLetter? One;
}

/// <summary>The address of a character, in an object.</summary>
internal sealed unsafe class OfLetter
{
    public char* At;
}

/// <summary>What a lambda gets that makes a text. It is a class of this library, so a model follows the lambda.</summary>
internal sealed class Maker
{
    public required Action Act;
    public int Read;
}

internal sealed class MakerWithObjects
{
    public required Action<object> Act;
}

/// <summary>Methods that give away the address of a character of a text that .NET has not finished, and then call code that nobody knows.</summary>
public static unsafe class Unfinished
{
    public static string InAStaticField(Action act) => string.Create(3, new Maker { Act = act }, static (to, by) =>
    {
        to.Fill('a');
        fixed (char* first = to)
        {
            KeptLetter.At = first;
            by.Act();
            KeptLetter.At = null;
        }
    });

    public static int InAnObject(Action act, int n)
    {
        var maker = new Maker { Act = act };
        string made = string.Create(2, maker, static (to, by) =>
        {
            to.Fill('a');
            fixed (char* first = to)
            {
                KeptLetter.One = new OfLetter { At = first + 1 };
                by.Act();
                KeptLetter.One = null;
                by.Read = first[1];
            }
        });
        return maker.Read + made[0] + (100 * made[1]) + n;
    }

    public static char InAnObjectThatIsGiven(Action<object> act) => string.Create(1, new MakerWithObjects { Act = act }, static (to, by) =>
    {
        fixed (char* first = to) by.Act(new OfLetter { At = first });
    })[0];

    /// <summary>The address is of no text, but of an array. The call can change that as well.</summary>
    public static int OfAnArray(Action act, int n)
    {
        char[] letters = new char[n & 3];
        fixed (char* first = letters)
        {
            KeptLetter.At = first;
            act();
            KeptLetter.At = null;
        }
        return letters.Length == 0 ? -1 : letters[0];
    }

    /// <summary>Nobody changes a text when it is finished.</summary>
    public static int WhenItIsFinished(Action act, int n)
    {
        string made = string.Create(3, new Maker { Act = act, Read = n }, static (to, by) => to.Fill((char)('a' + (by.Read & 7))));
        act();
        return made[1] + made.Length;
    }
}
