// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Two types that are written in one way. Two libraries of a program can each have an <c>enum</c> with one name, of which only one can be negative. A type can have the name <c>@int</c>, and <c>A&lt;int&gt;.B</c> is another
/// type than <c>A.B&lt;int&gt;</c>. What Diesis says about a method must not depend on which of the two it met first.
/// </summary>
public sealed class TwinTypesTests
{
    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static;
    private const TypeAttributes OnlyShared = TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract;

    /// <summary>The names of the libraries and the number that <c>Twin.Level</c> is made of in each.</summary>
    private static readonly (string Name, Type Number)[] s_twins = [("Left", typeof(byte)), ("Right", typeof(sbyte))];

    [Theory]
    [InlineData("Maybe")]
    [InlineData("Handed")]
    [InlineData("InAnArray")]
    [InlineData("InATuple")]
    public void A_model_does_not_depend_on_which_of_two_types_with_one_name_came_first(string way)
        => InAFolder(folder =>
        {
            foreach ((string name, Type number) in s_twins) Save(folder, name, module => WriteLevel(module, name, number, way));
            string[] alone = [.. s_twins.Select(t => ModelIn(Open(folder, t.Name), t.Name))];
            // A negative number stays one in the library where it can be one.
            Assert.DoesNotContain("signExtend", alone[0], StringComparison.Ordinal);
            Assert.Contains("signExtend", alone[1], StringComparison.Ordinal);
            for (int first = 0; first < 2; first++)
            {
                using CodeLibrary library = Open(folder, s_twins[first].Name);
                foreach (int k in new[] { first, 1 - first }) Assert.Equal(alone[k], ModelIn(library, s_twins[k].Name, isKept: true));
            }

            string ModelIn(CodeLibrary library, string name, bool isKept = false)
            {
                var models = new CodeModels();
                models.Add(Assert.Single(CodeModels.Find(library.Open(Path.Combine(folder, name + ".dll")), name + ".Of")));
                string text = models.Write();
                if (!isKept) library.Dispose();
                return text;
            }
        });

    // Of(v) is (int)(Level)v, and the level stands for a type parameter on the way.
    private static void WriteLevel(ModuleBuilder module, string library, Type number, string way)
    {
        EnumBuilder made = module.DefineEnum("Twin.Level", TypeAttributes.Public, number);
        made.DefineLiteral("None", Convert.ChangeType(0, number, CultureInfo.InvariantCulture));
        Type level = made.CreateType();
        TypeBuilder type = module.DefineType(library, OnlyShared);
        MethodBuilder same = Same(type);
        ILGenerator code = type.DefineMethod("Of", Shared, typeof(int), [typeof(int)]).GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(number == typeof(byte) ? OpCodes.Conv_U1 : OpCodes.Conv_I1);
        switch (way)
        {
            case "Handed":
                code.Emit(OpCodes.Call, same.MakeGenericMethod(level));
                break;
            case "InAnArray":
                LocalBuilder array = code.DeclareLocal(level.MakeArrayType()), kept = code.DeclareLocal(level);
                code.Emit(OpCodes.Stloc, kept);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Newarr, level);
                code.Emit(OpCodes.Stloc, array);
                code.Emit(OpCodes.Ldloc, array);
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldloc, kept);
                code.Emit(OpCodes.Stelem, level);
                code.Emit(OpCodes.Ldloc, array);
                code.Emit(OpCodes.Call, same.MakeGenericMethod(level.MakeArrayType()));
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldelem, level);
                break;
            default:
                Type open = way == "Maybe" ? typeof(Nullable<>) : typeof(ValueTuple<>), whole = open.MakeGenericType(level);
                LocalBuilder some = code.DeclareLocal(whole);
                code.Emit(OpCodes.Newobj, TypeBuilder.GetConstructor(whole, open.GetConstructors()[0]));
                code.Emit(OpCodes.Stloc, some);
                code.Emit(OpCodes.Ldloca, some);
                if (way == "Maybe") code.Emit(OpCodes.Call, TypeBuilder.GetMethod(whole, open.GetMethod("get_Value")!));
                else code.Emit(OpCodes.Ldfld, TypeBuilder.GetField(whole, open.GetField("Item1")!));
                break;
        }
        code.Emit(OpCodes.Ret);
        type.CreateType();
    }

    /// <summary>A file of models has one name for each method and type. When both types come into one file, the second one has no name left.</summary>
    [Fact]
    public void One_file_of_models_has_no_room_for_two_types_with_one_name()
        => InAFolder(folder =>
        {
            foreach ((string name, Type number) in s_twins) Save(folder, name, module => WriteLevel(module, name, number, "Maybe"));
            using CodeLibrary library = Open(folder, "Left");
            var models = new CodeModels();
            models.Add(Assert.Single(CodeModels.Find(library.Open(Path.Combine(folder, "Left.dll")), "Left.Of")));
            CilMethod other = Assert.Single(CodeModels.Find(library.Open(Path.Combine(folder, "Right.dll")), "Right.Of"));
            Assert.Contains("with one name in Lean", Assert.Throws<NotModeledException>(() => models.Add(other)).Message, StringComparison.Ordinal);
        });

    /// <summary>A generic method asks whether it was given one of the two types. Both questions are asked of one library, in both orders.</summary>
    [Theory]
    [InlineData("int")]
    [InlineData("A<int>.B")]
    public void A_generic_method_tells_types_apart_that_are_written_in_one_way(string written)
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                Type wanted = typeof(int), other;
                if (written == "int")
                {
                    EnumBuilder made = module.DefineEnum("int", TypeAttributes.Public, typeof(byte));
                    made.DefineLiteral("None", (byte)0);
                    other = made.CreateType();
                }
                else
                {
                    // A<T> with B in it, and A with B<T> in it. The compiler of C# gives B the type parameter of A, too.
                    TypeBuilder generic = module.DefineType("A`1", TypeAttributes.Public), plain = module.DefineType("A", TypeAttributes.Public);
                    generic.DefineGenericParameters("T");
                    TypeBuilder inGeneric = generic.DefineNestedType("B", TypeAttributes.NestedPublic), inPlain = plain.DefineNestedType("B`1", TypeAttributes.NestedPublic);
                    inGeneric.DefineGenericParameters("T");
                    inPlain.DefineGenericParameters("T");
                    foreach (TypeBuilder one in (TypeBuilder[])[generic, inGeneric, plain, inPlain]) one.CreateType();
                    (wanted, other) = (inGeneric.MakeGenericType(typeof(int)), inPlain.MakeGenericType(typeof(int)));
                }
                TypeBuilder user = module.DefineType("User", OnlyShared);
                MethodBuilder isIt = user.DefineMethod("IsIt", Shared);
                GenericTypeParameterBuilder any = isIt.DefineGenericParameters("T")[0];
                isIt.SetReturnType(typeof(bool));
                isIt.SetParameters();
                ILGenerator code = isIt.GetILGenerator();
                foreach (Type type in (Type[])[any, wanted])
                {
                    code.Emit(OpCodes.Ldtoken, type);
                    code.Emit(OpCodes.Call, typeof(Type).GetMethod(nameof(Type.GetTypeFromHandle))!);
                }
                code.Emit(OpCodes.Call, typeof(Type).GetMethod("op_Equality")!);
                code.Emit(OpCodes.Ret);
                foreach ((string name, Type type) in new[] { ("True", wanted), ("False", other) })
                {
                    code = user.DefineMethod(name, Shared, typeof(bool), []).GetILGenerator();
                    code.Emit(OpCodes.Call, isIt.MakeGenericMethod(type));
                    code.Emit(OpCodes.Ret);
                }
                user.CreateType();
            });
            foreach (string[] order in (string[][])[["True", "False"], ["False", "True"]])
            {
                using CodeLibrary library = Open(folder, "Written");
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                foreach (string name in order)
                {
                    var models = new CodeModels();
                    models.Add(Assert.Single(CodeModels.Find(read, "User." + name)));
                    Assert.Contains(name == "True" ? ".value true" : ".value false", models.Write(), StringComparison.Ordinal);
                    Assert.DoesNotContain(name == "True" ? ".value false" : ".value true", models.Write(), StringComparison.Ordinal);
                }
            }
            InDotnet(folder, "Written", assembly =>
            {
                foreach (string name in (string[])["True", "False"]) Assert.Equal(name == "True", assembly.GetType("User")!.GetMethod(name)!.Invoke(null, null));
            });
        });

    /// <summary><c>(object)x is Twin.Kind</c>, where <c>x</c> is of the class with this name in another library.</summary>
    [Theory]
    [InlineData("Left", true)]
    [InlineData("Right", false)]
    public void An_object_is_not_of_a_class_that_has_only_the_name_of_its_own(string asked, bool isOne)
        => InAFolder(folder =>
        {
            var kinds = new Dictionary<string, Type>();
            foreach ((string name, _) in s_twins)
            {
                Save(folder, name, module =>
                {
                    TypeBuilder kind = module.DefineType("Twin.Kind", TypeAttributes.Public | TypeAttributes.Sealed);
                    kind.DefineField("N", typeof(int), FieldAttributes.Public | FieldAttributes.InitOnly);
                    kinds[name] = kind.CreateType();
                });
            }
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                ILGenerator code = user.DefineMethod("Is", Shared, typeof(bool), [kinds["Left"]]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Isinst, kinds[asked]);
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Cgt_Un);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            string path = Path.Combine(folder, "Written.dll");
            if (isOne) Assert.NotEmpty(CompiledCodeTests.ModelsOf(path, "User.Is").Methods);
            else Assert.Equal("the instruction isinst", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Is")).Construct);
            InDotnet(folder, "Written", assembly =>
            {
                MethodInfo method = assembly.GetType("User")!.GetMethod("Is")!;
                Assert.Equal(isOne, method.Invoke(null, [Activator.CreateInstance(method.GetParameters()[0].ParameterType)]));
            });
        });

    /// <summary>C# has no two types with one name in one library. When a file has them, a name says nothing.</summary>
    [Fact]
    public void A_name_that_one_library_has_twice_names_nothing()
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                TypeBuilder outer = module.DefineType("N.Outer", TypeAttributes.Public), nested = outer.DefineNestedType("Inner", TypeAttributes.NestedPublic), plain = module.DefineType("N.Outer.Inner", TypeAttributes.Public);
                foreach (TypeBuilder type in (TypeBuilder[])[outer, nested, plain]) type.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            Assert.True(read.TryFindType("N.Outer", out _));
            Assert.Equal("one of two types with the name N.Outer.Inner", Assert.Throws<NotModeledException>(() => read.TryFindType("N.Outer.Inner", out _)).Construct);
        });

    /// <summary>A test that needs a generic method for both types needs two things, and a proof about one of them does not take its place.</summary>
    [Fact]
    public void An_old_test_uses_a_method_once_for_each_of_two_types_with_one_name()
        => InAFolder(folder =>
        {
            var levels = new List<Type>();
            foreach ((string name, Type number) in s_twins)
            {
                Save(folder, name, module =>
                {
                    EnumBuilder made = module.DefineEnum("Twin.Level", TypeAttributes.Public, number);
                    levels.Add(made.CreateType());
                });
            }
            MethodInfo? same = null;
            Save(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Project", OnlyShared);
                same = Same(type);
                type.CreateType();
            });
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                ILGenerator code = user.DefineMethod("Use", Shared, typeof(void), []).GetILGenerator();
                foreach (Type level in levels)
                {
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Call, same!.MakeGenericMethod(level));
                    code.Emit(OpCodes.Pop);
                }
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll"));
            CilMethod test = Assert.Single(CodeModels.Find(own, "User.Use"));
            CodeUse[] uses = [.. ReplacedTest.Read(own, [test.Handle], [], static name => name == "Project", []).Where(static u => u.Text.Contains("Same", StringComparison.Ordinal))];
            Assert.Equal(2, uses.Length);
            Assert.Equal(uses[0].Text, uses[1].Text);
            Assert.False(uses[0].Is(uses[1]));
            Assert.True(uses[0].Is(ReplacedTest.UseOf(uses[0].Method!)));
        });

    /// <summary>A name in a claim is looked for among all methods of its type. One of these can have a parameter that Diesis cannot name, and the test is told so.</summary>
    [Fact]
    public void A_claim_that_names_a_method_beside_an_unreadable_one_has_a_result()
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                foreach (Type type in (Type[])[typeof(int), user.MakeArrayType(33)])
                {
                    ILGenerator code = user.DefineMethod(type == typeof(int) ? "Next" : "Odd", Shared, typeof(int), [type]).GetILGenerator();
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Ret);
                }
                user.CreateType();
            });
            var context = new AssemblyLoadContext("twins", isCollectible: true);
            try
            {
                (string states, string print) = CodeProofsTests.Agreed("Claims.sign_is_one_of_three");
                ClaimResult result = CodeProofsTests.Proofs.Check(new CodeClaim
                {
                    Theorem = "Claims.sign_is_one_of_three",
                    States = states,
                    Fingerprint = print,
                    AboutNames = ["User.Next, Written"],
                    AboutTypes = [context.LoadFromAssemblyPath(Path.Combine(folder, "Written.dll")).GetType("User")!],
                });
                Assert.Equal(ClaimStatus.CodeChanged, result.Status);
                Assert.Contains("an array with more than 32 dimensions", result.Message, StringComparison.Ordinal);
            }
            finally
            {
                context.Unload();
            }
        });

    /// <summary>
    /// A model says of an exception only what its type is called. Two methods that throw types with one name would be the same in a file, and in .NET somebody who catches the one lets the other pass.
    /// </summary>
    [Fact]
    public void One_file_of_models_has_no_room_for_two_exceptions_with_one_name()
        => InAFolder(folder =>
        {
            foreach ((string name, _) in s_twins)
            {
                Save(folder, name, module =>
                {
                    TypeBuilder type = module.DefineType("Twin.Failed", TypeAttributes.Public, typeof(Exception));
                    ConstructorBuilder made = type.DefineDefaultConstructor(MethodAttributes.Public);
                    type.CreateType();
                    TypeBuilder user = module.DefineType(name, OnlyShared);
                    ILGenerator code = user.DefineMethod("Fail", Shared, typeof(int), []).GetILGenerator();
                    code.Emit(OpCodes.Newobj, made);
                    code.Emit(OpCodes.Throw);
                    user.CreateType();
                });
            }
            using CodeLibrary library = Open(folder, "Left");
            CilMethod[] both = [.. s_twins.Select(t => Assert.Single(CodeModels.Find(library.Open(Path.Combine(folder, t.Name + ".dll")), t.Name + ".Fail")))];
            foreach (CilMethod one in both) Assert.Contains("Twin.Failed", TextOf(one), StringComparison.Ordinal);
            var models = new CodeModels();
            models.Add(both[0]);
            Assert.Equal("an exception with the name of another", Assert.Throws<NotModeledException>(() => models.Add(both[1])).Construct);

            static string TextOf(CilMethod method)
            {
                var models = new CodeModels();
                models.Add(method);
                return models.Write();
            }
        });

    /// <summary>A program can give a type of its own the name of one of .NET. It does not behave like that one.</summary>
    [Theory]
    [InlineData("System.Int32", "N2", typeof(FormatException))]
    [InlineData("System.Nullable`1", null, typeof(InvalidOperationException))]
    public void A_type_with_the_name_of_one_of_dotnet_is_not_written_like_it(string name, string? format, Type thrown)
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                Type given;
                if (format is not null)
                {
                    given = module.DefineEnum(name, TypeAttributes.Public, typeof(byte)).CreateType();
                }
                else
                {
                    TypeBuilder type = module.DefineType(name, TypeAttributes.Public | TypeAttributes.Sealed, typeof(ValueType));
                    type.DefineGenericParameters("T");
                    ILGenerator text = type.DefineMethod(nameof(ToString), MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(string), []).GetILGenerator();
                    text.Emit(OpCodes.Newobj, typeof(InvalidOperationException).GetConstructor([])!);
                    text.Emit(OpCodes.Throw);
                    given = type.CreateType().MakeGenericType(typeof(int));
                }
                // int n = $"{x:N2}".Length; return 1;
                TypeBuilder user = module.DefineType("User", OnlyShared);
                ILGenerator code = user.DefineMethod("Write", Shared, typeof(int), [given]).GetILGenerator();
                Type handler = typeof(DefaultInterpolatedStringHandler), any = Type.MakeGenericMethodParameter(0);
                LocalBuilder written = code.DeclareLocal(handler);
                code.Emit(OpCodes.Ldloca, written);
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Call, handler.GetConstructor([typeof(int), typeof(int)])!);
                code.Emit(OpCodes.Ldloca, written);
                code.Emit(OpCodes.Ldarg_0);
                if (format is not null) code.Emit(OpCodes.Ldstr, format);
                code.Emit(OpCodes.Call, handler.GetMethod("AppendFormatted", 1, format is null ? [any] : [any, typeof(string)])!.MakeGenericMethod(given));
                code.Emit(OpCodes.Ldloca, written);
                code.Emit(OpCodes.Call, handler.GetMethod("ToStringAndClear")!);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Path.Combine(folder, "Written.dll"), "User.Write"));
            InDotnet(folder, "Written", assembly =>
            {
                MethodInfo method = assembly.GetType("User")!.GetMethod("Write")!;
                object given = Activator.CreateInstance(method.GetParameters()[0].ParameterType)!;
                Assert.Equal(thrown, Assert.Throws<TargetInvocationException>(() => method.Invoke(null, [given])).InnerException!.GetType());
            });
        });

    /// <summary>The static constructor puts a text into an array of a class that is called <c>string</c>, so it fails, and with it every method of its class.</summary>
    [Fact]
    public void An_array_of_a_class_with_the_name_string_has_no_room_for_a_text()
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                TypeBuilder named = module.DefineType("string", TypeAttributes.Public), user = module.DefineType("User", OnlyShared);
                named.CreateType();
                FieldBuilder kept = user.DefineField("Kept", typeof(object), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
                ILGenerator code = user.DefineTypeInitializer().GetILGenerator();
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Newarr, named);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldstr, "a");
                code.Emit(OpCodes.Stelem_Ref);
                code.Emit(OpCodes.Stsfld, kept);
                code.Emit(OpCodes.Ret);
                code = user.DefineMethod("Get", Shared, typeof(int), []).GetILGenerator();
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Path.Combine(folder, "Written.dll"), "User.Get"));
            InDotnet(folder, "Written", assembly =>
            {
                MethodInfo method = assembly.GetType("User")!.GetMethod("Get")!;
                Assert.IsType<TypeInitializationException>(Assert.Throws<TargetInvocationException>(() => method.Invoke(null, null)).InnerException);
            });
        });

    /// <summary>Of null for an array .NET makes an empty span. A span itself is a struct, and null in its place is damaged code.</summary>
    [Theory]
    [InlineData(typeof(int[]), true)]
    [InlineData(typeof(Span<int>), false)]
    public void Null_becomes_an_empty_span_only_in_place_of_an_array(Type given, bool hasModel)
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                ILGenerator code = user.DefineMethod("Cast", Shared, typeof(ReadOnlySpan<int>), []).GetILGenerator();
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Call, (given.IsArray ? typeof(ReadOnlySpan<int>) : given).GetMethod("op_Implicit", [given])!);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            string path = Path.Combine(folder, "Written.dll");
            if (hasModel) Assert.Contains(".value #[]", CompiledCodeTests.ModelsOf(path, "User.Cast").Write(), StringComparison.Ordinal);
            else Assert.Equal("null in place of a span", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Cast")).Construct);
        });

    // ---- how they are written --------------------------------------------------------------

    private static MethodBuilder Same(TypeBuilder type)
    {
        MethodBuilder same = type.DefineMethod("Same", Shared);
        GenericTypeParameterBuilder any = same.DefineGenericParameters("T")[0];
        same.SetReturnType(any);
        same.SetParameters(any);
        ILGenerator code = same.GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ret);
        return same;
    }

    private static void Save(string folder, string name, Action<ModuleBuilder> write)
    {
        var assembly = new PersistedAssemblyBuilder(new AssemblyName(name), typeof(object).Assembly);
        write(assembly.DefineDynamicModule(name));
        assembly.Save(Path.Combine(folder, name + ".dll"));
    }

    private static CodeLibrary Open(string folder, string name) => CodeLibrary.Beside(Path.Combine(folder, name + ".dll"));

    private static void InAFolder(Action<string> then)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-twins-").FullName;
        try
        {
            then(folder);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    private static void InDotnet(string folder, string name, Action<Assembly> then)
    {
        var context = new AssemblyLoadContext("twins", isCollectible: true);
        context.Resolving += (own, wanted) => File.Exists(Path.Combine(folder, wanted.Name + ".dll")) ? CompiledCodeSupport.LoadCopy(own, Path.Combine(folder, wanted.Name + ".dll")) : null;
        then(CompiledCodeSupport.LoadCopy(context, Path.Combine(folder, name + ".dll")));
        context.Unload();
    }
}
