// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Where an object goes that one call makes. That code of the program has made it does not say that nobody else has it: a property can give it away, and then its public methods are called by others with what they like. So it is followed from where it is
/// made through each method that gets it and each field in which it stands. When all of these ways end, the calls on it that were found there are all that there are.
/// </summary>
internal sealed partial class ClassesGiven
{
    /// <summary>After this many places nobody knows where else it goes.</summary>
    private const int MostPlaces = 3000;

    /// <summary>The ways of the objects that one call makes.</summary>
    private sealed class Ways
    {
        /// <summary>Who else can have such an object, or where it is not followed. Null when all of its ways end.</summary>
        public string? GoesTo { get; set; }

        /// <summary>For a method, the calls of it on such an object.</summary>
        public Dictionary<(CodeAssembly, MethodDefinitionHandle), HashSet<(CilMethod Caller, int Site)>> Calls { get; } = [];

        /// <summary>Where a method writes to a field of such an object: the method, and the number of this in its shape.</summary>
        public HashSet<(CodeAssembly, MethodDefinitionHandle, int Store)> Stores { get; } = [];

        /// <summary>Where a method names a field of such an object, in the same way.</summary>
        public HashSet<(CodeAssembly, MethodDefinitionHandle, int Field)> Fields { get; } = [];
    }

    private readonly Dictionary<Maker, Ways> _ways = [];

    private Ways WaysFrom(Maker made)
    {
        made = made with { IsOfThisCall = false };
        if (_ways.TryGetValue(made, out Ways? known)) return known;
        var ways = new Ways();
        try
        {
            ways.GoesTo = ConstructorsFor(made) is [var first, ..] && !CodeTypes.IsStruct(MemoryCode.TypeOf(first.Called)) ? new Walk(this, ways, first.Called).Goes(made) : made.Method.Display;
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            ways.GoesTo = "code that cannot be read";
        }
        _ways.Add(made, ways);
        return ways;
    }

    /// <summary>Whether it is known of an object that only the code has it that was followed.</summary>
    private bool IsKept(Maker? made) => made is not null && WaysFrom(made).GoesTo is null;

    /// <summary>Follows an object through the code.</summary>
    /// <param name="all">What it is part of.</param>
    /// <param name="ways">What is found.</param>
    /// <param name="constructor">The constructor that runs first. It says of which class the object is.</param>
    private sealed class Walk(ClassesGiven all, Ways ways, CilMethod constructor)
    {
        /// <summary>Where the object is in the code of a method.</summary>
        /// <param name="Method">The method with its types.</param>
        /// <param name="At">Where it is there.</param>
        /// <param name="By">The call of this method that is known to have led there.</param>
        private readonly record struct Place(CilMethod Method, Origin At, Maker? By);

        private readonly CilType _type = MemoryCode.TypeOf(constructor);
        private readonly Queue<Place> _open = [];
        private readonly HashSet<Place> _seen = [];

        /// <summary>For what a method is given, where it is again when the method returns it. Null as long as it does not.</summary>
        private readonly Dictionary<(CilMethod, int Argument), (HashSet<Place> Results, bool IsReturned)> _given = [];

        private readonly HashSet<(CodeAssembly, FieldDefinitionHandle, string Types)> _fields = [];

        /// <summary>Who else can have the object, or null.</summary>
        public string? Goes(Maker made)
        {
            if (all.ShapeIn(made.Method) is not { } shape || Array.FindIndex(shape.Made, m => m.Offset == made.Call) is not (>= 0 and var number)) return made.Method.Display;
            Go(new Place(made.Method, new Origin(From.Made, number), made.By));
            Go(new Place(constructor, new Origin(From.Argument, 0), null));
            // What is done with it at its end, .NET calls and no code.
            (CodeAssembly home, TypeDefinitionHandle type) = CilMethod.DefinitionOf(_type, constructor.Assembly);
            if (home.HasFinalizer(type)) return $"the end of a {_type.Text}";
            while (_open.TryDequeue(out Place one))
            {
                if (_seen.Count > MostPlaces || GrowingTypes.IsTooLong(one.Method)) return "more places than are followed";
                if (Follow(one) is { } to) return to;
            }
            return null;
        }

        private void Go(Place to)
        {
            if (_seen.Add(to)) _open.Enqueue(to);
        }

        private string? Follow(Place one)
        {
            (CilMethod method, Origin at, Maker? by) = one;
            if (all.ShapeIn(method) is not { } shape) return method.Display;
            Uses uses = shape.Used.GetValueOrDefault(at);
            // An element of an array can be read by whoever has the array.
            if ((uses & (Uses.Other | Uses.InArray)) != 0) return method.Display;
            var follower = new Follower(all, method, shape, static _ => Answer.Any);
            if ((uses & Uses.Cast) != 0)
                for (int i = 0; i < shape.Made.Length; i++)
                    if (shape.Made[i].Operation != ILOpCode.Newobj && IsAmong(shape.Made[i].From)) Go(one with { At = new Origin(From.Made, i) });
            if ((uses & Uses.Called) != 0)
                foreach (Site site in shape.Calls)
                    for (int i = 0; i < site.Given.Length; i++)
                        if (IsAmong(site.Given[i]) && Given(one, follower.Called(site), site, i) is { } to) return to;
            for (int i = 0; i < shape.Fields.Length; i++) if (IsAmong(shape.Fields[i].On)) ways.Fields.Add((method.Assembly, method.Handle, i));
            for (int i = 0; i < shape.Stores.Length; i++)
            {
                (EntityHandle token, Origin[] on, Origin[] value) = shape.Stores[i];
                if (IsAmong(on)) ways.Stores.Add((method.Assembly, method.Handle, i));
                if ((uses & Uses.Stored) != 0 && IsAmong(value) && Stored(method, token) is { } to) return to;
            }
            return (uses & Uses.Returned) != 0 ? Returned(one, shape) : null;

            bool IsAmong(Origin[] some) => shape.Ends(some).Contains(at);
        }

        /// <summary>A call gets the object.</summary>
        private string? Given(Place place, CilMethod called, Site site, int number)
        {
            Place result = place with { At = new Origin(From.Result, site.Number) };
            bool isNew = site.Operation == ILOpCode.Newobj, isOn = number == 0 && !isNew && !called.IsStatic;
            if (called.Assembly.Name == "System.Private.CoreLib")
            {
                switch (called.TypeName, called.Name)
                {
                    // A copy has the same in it, and it is not told apart here.
                    case ("System.Object", "MemberwiseClone") or ("System.Runtime.CompilerServices.Unsafe", "As") when called.TypeArguments.Count <= 1:
                        Go(result);
                        return null;
                    case ("System.Object", "GetType" or "ReferenceEquals") or ("System.Threading.Monitor", _) or ("System.GC", "KeepAlive" or "SuppressFinalize" or "ReRegisterForFinalize") or ("System.Runtime.CompilerServices.RuntimeHelpers", "GetHashCode"):
                        return null;
                }
            }
            // Whoever has a delegate has the object in it, too.
            if (CodeTypes.IsDelegate(called.Assembly, called.DeclaringType)) return called.Display;
            CilMethod runs = called;
            if (site.Constrained is not null || called.IsAbstract || (site.Operation == ILOpCode.Callvirt && called.IsOverridable))
            {
                // Of another object that is called, nobody knows here of which class it is.
                if (!isOn || MemoryCode.AsSeenBy(called, _type) is not { } seen || MemoryCode.RunBy(seen, _type) is not { } own) return called.Display;
                runs = own;
            }
            if (isOn)
            {
                if (!ways.Calls.TryGetValue((runs.Assembly, runs.Handle), out HashSet<(CilMethod, int)>? calls)) ways.Calls.Add((runs.Assembly, runs.Handle), calls = []);
                calls.Add((place.Method, site.Number));
            }
            int argument = number + (isNew ? 1 : 0);
            Go(new Place(runs, new Origin(From.Argument, argument), null));
            if (!_given.TryGetValue((runs, argument), out var known)) _given.Add((runs, argument), known = ([], false));
            known.Results.Add(result);
            if (known.IsReturned) Go(result);
            return null;
        }

        /// <summary>It is written to a field. Then it is wherever the field is read.</summary>
        private string? Stored(CilMethod method, EntityHandle token)
        {
            (CodeAssembly assembly, FieldDefinitionHandle field) = CodeTypes.FieldOf(method.Assembly, token);
            string name = $"{assembly.NameOf(assembly.Metadata.GetFieldDefinition(field).GetDeclaringType())}.{assembly.Metadata.GetString(assembly.Metadata.GetFieldDefinition(field).Name)}";
            if (all.WhoWrites(assembly, field) != Writers.Here || !IsHidden(assembly, field) || all.MentionsIn(assembly) is not { } mentions) return name;
            CilType[] types = [.. TypesOfOwner(method.Assembly, token, method.Context)];
            if (!_fields.Add((assembly, field, string.Join(", ", types.Select(static t => t.Text))))) return null;
            foreach (MethodDefinitionHandle handle in mentions.By[field])
            {
                var open = new CilMethod(assembly, handle);
                if (all.ShapeIn(open) is not { } shape) return open.Display;
                // Whoever has the name of the field can read it.
                if (Array.Exists(shape.Stores, s => s.On == s_anywhere && CodeTypes.FieldOf(assembly, s.Field) == (assembly, field))) return name;
                for (int i = 0; i < shape.Fields.Length; i++)
                    if (CodeTypes.FieldOf(assembly, shape.Fields[i].Token) == (assembly, field) && ContextFor(open, shape.Fields[i].Token, types) is { } context) Go(new Place(new CilMethod(assembly, handle, context), new Origin(From.Field, i), null));
            }
            return null;
        }

        /// <summary>A method gives it back.</summary>
        private string? Returned(Place place, Shape shape)
        {
            (CilMethod method, Origin at, Maker? by) = place;
            if (at.Kind == From.Argument)
            {
                // Each call gets what it has handed over itself.
                if (!_given.TryGetValue((method, at.Number), out var known)) return method.Display;
                _given[(method, at.Number)] = known with { IsReturned = true };
                foreach (Place one in known.Results) Go(one);
                return null;
            }
            if (by is not null)
            {
                if (all.SiteAt(by) is not { } site) return by.Method.Display;
                Go(new Place(by.Method, new Origin(From.Result, site.Number), by.By));
                return null;
            }
            // What is internal in .NET, other parts of it can call as well, and these are not asked.
            if (IsForOthers(method) || (method.Assembly.IsPartOfDotnet && CodeTypes.HasFriends(method.Assembly))) return $"who calls {method.Display}";
            CallersOf callers = all.CallersOfOne(method, isOnlyOfProgram: false);
            if (callers.Missing.Lost is { } lost) return lost;
            foreach ((CilMethod caller, Site site, _) in callers.Found) Go(new Place(caller, new Origin(From.Result, site.Number), null));
            return null;
        }
    }

    /// <summary>What a method was given that ran on an object whose ways all end.</summary>
    private Answer OfArgumentOn(Question asked, Func<Question, Answer> ask)
    {
        (CilMethod method, int argument, Maker made) = (asked.Method!, asked.Argument!.Value, asked.Made!);
        Answer found = Answer.None;
        foreach ((CilMethod caller, int number) in WaysFrom(made).Calls.GetValueOrDefault((method.Assembly, method.Handle), []))
        {
            Shape shape = ShapeIn(caller)!;
            Site site = shape.Calls[number];
            Maker? its = IsThis(caller, shape, site.Given[0]) ? made : null;
            found = Both(found, Crossed(caller, method, WithArguments(ask(new Question(caller, null, default, "") { Call = site.Offset, Given = argument, Made = its }), caller, ask, made: its)));
        }
        return Closed(found, argument < MemoryCode.ParametersOf(method).Count() ? MemoryCode.ParametersOf(method).ElementAt(argument).Type : null);
    }
}
