// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The model of the kernel's own check of a declaration, with some thousand methods below it, runs in the memory of a real checker. After it, .NET runs the same check, and both have to leave the same behind: the answer, or the exception, and
/// each object that the checker has.
/// </summary>
public class WholeCheckTests
{
    /// <summary>A checker with nothing in it, and a way to call its methods. It is a kernel of its own, since other tests use the one that is loaded.</summary>
    private sealed class World
    {
        private readonly Assembly _loaded;
        private readonly object _names, _levels, _terms;
        private readonly MemoryRuns _runs;
        private readonly RealCall _add;
        private readonly MethodModel _model;

        public object Checker { get; }

        public World(CodeLibrary library, CodeAssembly assembly, Assembly loaded)
        {
            _loaded = loaded;
            _names = Made("NameTable");
            _levels = Made("LevelArena");
            _terms = Made("ExprArena", _levels);
            Checker = Made("TypeChecker", Made("Env"), _terms);
            CilMethod add = assembly.Metadata.TypeDefinitions.Where(t => assembly.NameOf(t) == "Diesis.TypeChecker").SelectMany(t => CilMethod.OfType(assembly, t)).Single(static m => m.Name == "AddDeclaration");
            // This is the one that `diesis --model` writes: of a delegate that a method is given, it knows who gives it.
            add = CodeModels.Closest(add);
            CodeModels.InMemoryWithCallees(add);
            // The one that stands in a file of Lean. It knows the classes of the objects that the methods of the kernel give each other.
            _model = CodeModels.InMemoryOf(CodeModels.Closest(add));
            _add = new RealCall(TypeOf("TypeChecker").GetMethod("AddDeclaration")!);
            _runs = new MemoryRuns(library, loaded) { MaxSteps = 50_000_000, MostObjects = 20_000 };
        }

        private Type TypeOf(string name) => _loaded.GetType("Diesis." + name, throwOnError: true)!;

        /// <summary>A new object. What the constructor takes besides has a value of its own.</summary>
        private object Made(string type, params object?[] with)
            => TypeOf(type).GetConstructors().Single(c => c.GetParameters().Length >= with.Length && c.GetParameters().Skip(with.Length).All(static p => p.IsOptional)) is var constructor
                ? constructor.Invoke([.. with, .. constructor.GetParameters().Skip(with.Length).Select(static p => p.DefaultValue)]) : throw new InvalidOperationException(type);

        private static object Call(object on, string method, params object?[] with)
            => new RealCall(on.GetType().GetMethods().Single(m => m.Name == method && m.GetParameters().Length == with.Length)).Run([on, .. with]) is { Thrown: null, Result: { } result } ? result : throw new InvalidOperationException(method);

        private object Default => Enum.ToObject(TypeOf("BinderInfo"), 0);

        public object Name(string name) => Call(_names, "FromParts", (object)name.Split('.'));
        public object Level(int number) => Call(_levels, "Literal", number);
        public object Parameter(string name) => Call(_levels, "Param", Name(name));
        public object Sort(object level) => Call(_terms, "Sort", level);
        public object Variable(uint index) => Call(_terms, "BVar", index);
        public object Function(object type, object body) => Call(_terms, "Lam", Name("x"), type, body, Default);
        public object All(object type, object body) => Call(_terms, "Forall", Name("x"), type, body, Default);
        public object Let(object type, object value, object body) => Call(_terms, "Let", Name("x"), type, value, body);
        public object Of(object function, params object[] arguments) => arguments.Aggregate(function, (f, a) => Call(_terms, "App", f, a));

        public object Constant(string name, params object[] levels)
        {
            var all = Array.CreateInstance(TypeOf("LevelId"), levels.Length);
            for (int i = 0; i < levels.Length; i++) all.SetValue(levels[i], i);
            return Call(_terms, "Const", Name(name), new RealSpan(all, 0, all.Length));
        }

        /// <summary>Lets the model check a declaration, and then the kernel.</summary>
        /// <returns>How they compare. "returns" says that both accept it.</returns>
        public string Add(string kind, string name, object type, object? value, params string[] levels)
        {
            var parameters = Array.CreateInstance(TypeOf("NameId"), levels.Length);
            for (int i = 0; i < levels.Length; i++) parameters.SetValue(Name(levels[i]), i);
            (MemoryRunOutcome outcome, string about) = _runs.Compare(_model, _add, [Checker, Enum.Parse(TypeOf("ConstantKind"), kind), Name(name), parameters, type, value, Enum.ToObject(TypeOf("ReducibilityKind"), 1), null]);
            return $"{name}: {outcome} {about}";
        }

        public int Reached => _runs.Reached.Count;
    }

    [Fact]
    public void The_model_of_a_whole_check_ends_as_the_kernel_does()
    {
        string path = typeof(TypeChecker).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        var world = new World(library, library.Open(path), CompiledCodeSupport.LoadCopy(LoadedCopies.New("a kernel"), path));
        object prop = world.Sort(world.Level(0)), n = world.Constant("N"), f = world.Constant("f"), a = world.Constant("a"), p = world.Constant("P");
        var ends = new List<string>
        {
            world.Add("Axiom", "N", world.Sort(world.Level(1)), null),
            world.Add("Axiom", "a", n, null),
            world.Add("Axiom", "f", world.All(n, n), null),
            world.Add("Axiom", "P", world.All(n, prop), null),
            world.Add("Definition", "twice", world.All(n, n), world.Function(n, world.Of(f, world.Of(f, world.Variable(0))))),
            // The kernel has to unfold a definition for this, and for the next one that a function is what it does.
            world.Add("Theorem", "unfolds", world.All(world.Of(p, world.Of(world.Constant("twice"), a)), world.Of(p, world.Of(f, world.Of(f, a)))), world.Function(world.Of(p, world.Of(f, world.Of(f, a))), world.Variable(0))),
            world.Add("Theorem", "extends", world.All(world.All(world.All(n, n), prop), world.All(world.Of(world.Variable(0), f), world.Of(world.Variable(1), world.Function(n, world.Of(f, world.Variable(0)))))), world.Function(world.All(world.All(n, n), prop), world.Function(world.Of(world.Variable(0), f), world.Variable(0)))),
            world.Add("Definition", "same", world.All(world.Sort(world.Parameter("u")), world.All(world.Variable(0), world.Variable(1))), world.Function(world.Sort(world.Parameter("u")), world.Function(world.Variable(0), world.Variable(0))), "u"),
            world.Add("Definition", "lets", n, world.Let(n, world.Of(world.Constant("same", world.Level(1)), n, a), world.Of(f, world.Variable(0)))),
            // This proves something else, and this name is there already.
            world.Add("Theorem", "wrong", world.All(world.Of(p, a), world.Of(p, world.Of(f, a))), world.Function(world.Of(p, a), world.Variable(0))),
            world.Add("Definition", "twice", n, a),
        };
        Assert.Equal(
            ["N: Same returns", "a: Same returns", "f: Same returns", "P: Same returns", "twice: Same returns", "unfolds: Same returns", "extends: Same returns", "same: Same returns", "lets: Same returns", "wrong: Same throws", "twice: Same throws"], ends);
        // They go through a good part of the kernel.
        Assert.InRange(world.Reached, 2000, int.MaxValue);
        GC.KeepAlive(world.Checker);
    }
}
