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
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using System.Text.RegularExpressions;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Two types that are written in one way. Two libraries of a program can each have an <c>enum</c> with one name, of which only one can be negative. A type can have the name <c>@int</c>, and <c>A&lt;int&gt;.B</c> is another
/// type than <c>A.B&lt;int&gt;</c>. What Diesis says about a method must not depend on which of the two it met first.
/// </summary>
public sealed partial class TwinTypesTests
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
    [InlineData("(int, int)")]
    public void A_generic_method_tells_types_apart_that_are_written_in_one_way(string written)
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                Type wanted = typeof(int), other;
                if (written != "A<int>.B")
                {
                    EnumBuilder made = module.DefineEnum("int", TypeAttributes.Public, typeof(byte));
                    made.DefineLiteral("None", (byte)0);
                    other = made.CreateType();
                    // The same names in the same order. Which of the two is the number is not in them.
                    if (written == "(int, int)") (wanted, other) = (typeof(ValueTuple<,>).MakeGenericType(typeof(int), other), typeof(ValueTuple<,>).MakeGenericType(other, typeof(int)));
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

    /// <summary>The place of a type in a signature is a part of what tells it apart, and so is what an array is: <c>int[*]</c> has one dimension, too, and may begin at any number.</summary>
    [Fact]
    public void Types_with_the_same_names_in_them_have_different_keys()
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                Type own = module.DefineEnum("int", TypeAttributes.Public, typeof(byte)).CreateType(), pair = typeof(ValueTuple<,>);
                Type[] all =
                [
                    typeof(int), own, typeof(int[]), typeof(int[,]), own.MakeArrayType(), own.MakeArrayType(2), typeof(int[][]), typeof(int[,][]), typeof(int[][,]),
                    pair.MakeGenericType(typeof(int), own), pair.MakeGenericType(own, typeof(int)), pair.MakeGenericType(own, own), pair.MakeGenericType(typeof(int), typeof(int)),
                    typeof(List<>).MakeGenericType(pair.MakeGenericType(typeof(int), own)), typeof(List<>).MakeGenericType(pair.MakeGenericType(own, typeof(int))), typeof(int).MakeByRefType(), typeof(int).MakePointerType(),
                ];
                TypeBuilder user = module.DefineType("User", OnlyShared);
                foreach (string name in (string[])["First", "Second"])
                {
                    ILGenerator code = user.DefineMethod(name, Shared, typeof(void), all).GetILGenerator();
                    code.Emit(OpCodes.Ret);
                }
                user.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            CilType[] first = [.. Assert.Single(CodeModels.Find(read, "User.First")).Signature.ParameterTypes], second = [.. Assert.Single(CodeModels.Find(read, "User.Second")).Signature.ParameterTypes];
            Assert.Equal(first.Length, first.Select(static t => t.Key).Distinct().Count());
            for (int i = 0; i < first.Length; i++)
                for (int k = 0; k < second.Length; k++) Assert.Equal(i == k, first[i].SameAs(second[k]));
            // .NET writes `int[]` into a file when it is asked for an `int[*]`. Other tools do not.
            CilType row = read.Types.GetArrayType(first[0], new ArrayShape(1, [], []));
            Assert.All(first, t => Assert.False(t.SameAs(row)));
            Assert.False(read.Types.GetSZArrayType(row).SameAs(first[6]));
        });

    /// <summary>A library can have <c>N.A</c> in a namespace and in a class. They are two types, whatever they are called, and a model has one name for both.</summary>
    [Fact]
    public void Two_types_with_one_name_in_one_library_are_told_apart()
        => InAFolder(folder =>
        {
            Type[] twins = [];
            Save(folder, "Library", module =>
            {
                TypeBuilder outer = module.DefineType("N", TypeAttributes.Public), nested = outer.DefineNestedType("A", TypeAttributes.NestedPublic), plain = module.DefineType("N.A", TypeAttributes.Public);
                outer.CreateType();
                twins = [nested.CreateType(), plain.CreateType()];
            });
            Save(folder, "Written", module => WriteUser(module, twins));
            using (CodeLibrary library = Open(folder, "Written"))
            {
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                EntityHandle[] tokens = [.. Named(read, "N.A")];
                Assert.Equal(2, tokens.Length);
                Assert.NotEqual(read.IdentityOf(tokens[0]), read.IdentityOf(tokens[1]));
                foreach (EntityHandle token in tokens) Assert.Equal("one of two types with the name N.A", Assert.Throws<NotModeledException>(() => read.Resolve(token)).Construct);
            }
            // Without the library, nobody can say of any type of it which one it is, whoever is asked for first.
            File.Delete(Path.Combine(folder, "Library.dll"));
            for (int first = 0; first < 2; first++)
            {
                using CodeLibrary library = Open(folder, "Written");
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                foreach (EntityHandle token in first == 1 ? Named(read, "N.A").Reverse() : Named(read, "N.A"))
                    Assert.Equal("a type with the name N.A that is not found", Assert.Throws<NotModeledException>(() => read.IdentityOf(token)).Construct);
            }
        });

    /// <summary>The library was built again, and what was a type in another type is one in a namespace now. .NET does not find it under the old name.</summary>
    [Fact]
    public void A_type_in_another_type_is_not_the_one_in_a_namespace()
        => InAFolder(folder =>
        {
            Type[] asked = [];
            Save(folder, "Library", module =>
            {
                TypeBuilder outer = module.DefineType("Outer", TypeAttributes.Public), nested = outer.DefineNestedType("Inner", TypeAttributes.NestedPublic);
                outer.CreateType();
                asked = [nested.CreateType()];
            });
            Save(folder, "Written", module => WriteUser(module, asked));
            Assert.Null(Record.Exception(() => ResolveIn(folder)));
            InDotnet(folder, "Written", static assembly => Assert.Equal(false, assembly.GetType("User")!.GetMethod("Is0")!.Invoke(null, ["text"])));
            Save(folder, "Library", static module => module.DefineType("Outer.Inner", TypeAttributes.Public).CreateType());
            Assert.Equal("the missing type Outer.Inner", Assert.IsType<NotModeledException>(Record.Exception(() => ResolveIn(folder))).Construct);
            InDotnet(folder, "Written", static assembly => Assert.IsType<TypeLoadException>(Assert.Throws<TargetInvocationException>(() => assembly.GetType("User")!.GetMethod("Is0")!.Invoke(null, ["text"])).InnerException));

            static void ResolveIn(string folder)
            {
                using CodeLibrary library = Open(folder, "Written");
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                read.Resolve(Assert.Single(Named(read, "Outer.Inner")));
            }
        });

    /// <summary>Two libraries say of a type that it stands in the other one.</summary>
    [Fact]
    public void A_type_that_moves_in_a_circle_is_missing()
        => InAFolder(folder =>
        {
            Type[] asked = [];
            foreach (string name in (string[])["Left", "Right"]) Save(folder, name, module => asked = [module.DefineType("Moved", TypeAttributes.Public).CreateType()]);
            Save(folder, "Written", module => WriteUser(module, asked));
            foreach ((string name, string other) in new[] { ("Left", "Right"), ("Right", "Left") }) SaveMoving(folder, name, other, "Moved");
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            Assert.Equal("the missing type Moved", Assert.Throws<NotModeledException>(() => read.Resolve(Assert.Single(Named(read, "Moved")))).Construct);
        });

    /// <summary>An assembly can use two versions of a library at once. A program that loads each on its own has two types then, and there is one file here for both.</summary>
    [Fact]
    public void A_type_of_two_versions_of_a_library_is_not_known()
        => InAFolder(folder =>
        {
            var kinds = new List<Type>();
            for (int version = 1; version <= 2; version++)
                Save(folder, new AssemblyName("Library") { Version = new Version(version, 0) }, module => kinds.Add(module.DefineType("Kind", TypeAttributes.Public).CreateType()));
            Save(folder, "Written", module => WriteUser(module, [.. kinds]));
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            EntityHandle[] tokens = [.. Named(read, "Kind")];
            Assert.Equal(2, tokens.Length);
            foreach (EntityHandle token in tokens)
            {
                Assert.Equal("a type of one of two libraries with the name Library", Assert.Throws<NotModeledException>(() => read.Resolve(token)).Construct);
                Assert.Equal("a type of one of two libraries with the name Library", Assert.Throws<NotModeledException>(() => read.IdentityOf(token)).Construct);
            }
        });

    /// <summary>A library that sends the question on can refer to two versions of the one with the type. Then nobody knows which of them it means.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_type_that_moved_into_one_of_two_versions_of_a_library_is_not_known(int versions)
        => InAFolder(folder =>
        {
            Type[] asked = [];
            foreach (string name in (string[])["Far", "Library"]) Save(folder, name, module => asked = [module.DefineType("Moved", TypeAttributes.Public).CreateType()]);
            Save(folder, "Written", module => WriteUser(module, asked));
            SaveMoving(folder, "Library", "Far", "Moved", versions);
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            EntityHandle token = Assert.Single(Named(read, "Moved"));
            if (versions == 1) Assert.Equal("Far", read.Resolve(token).Assembly.Name);
            else Assert.Equal("a type of one of two libraries with the name Far", Assert.Throws<NotModeledException>(() => read.Resolve(token)).Construct);
        });

    /// <summary>A class is derived from another one of its own assembly, and names that as one of a library, which sends .NET back to here. When its file is missing, the class counts as one with others below it all the same.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_class_that_is_derived_from_by_way_of_another_library_is_not_the_last(bool isThere)
        => InAFolder(folder =>
        {
            Type? below = null;
            Save(folder, "Library", module => below = module.DefineType("Base", TypeAttributes.Public).CreateType());
            Save(folder, "Written", module =>
            {
                module.DefineType("Base", TypeAttributes.NotPublic).CreateType();
                module.DefineType("Alone", TypeAttributes.NotPublic).CreateType();
                module.DefineType("Derived", TypeAttributes.NotPublic, below).CreateType();
            });
            if (isThere) SaveMoving(folder, "Library", "Written", "Base");
            else File.Delete(Path.Combine(folder, "Library.dll"));
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            foreach ((string name, bool isLast) in new[] { ("Base", false), ("Alone", true), ("Derived", true) })
            {
                Assert.True(read.TryFindType(name, out TypeDefinitionHandle type));
                Assert.Equal(isLast, read.IsLast(type));
            }
        });

    /// <summary>
    /// A signature has a short form for <c>int</c>, and .NET also reads the long one, <c>valuetype System.Int32</c>. Both are one type, so <c>List&lt;int&gt;</c> can be written in two ways. No compiler writes the long form.
    /// A type of the program with this name is another one.
    /// </summary>
    [Theory]
    [InlineData(typeof(int), 0x11)]
    [InlineData(typeof(string), 0x12)]
    [InlineData(typeof(object), 0x12)]
    [InlineData(typeof(nint), 0x11)]
    [InlineData(typeof(decimal), 0x11)]
    public void A_signature_with_the_long_form_of_a_type_is_refused(Type type, byte kind)
        => InAFolder(folder =>
        {
            Save(folder, "Library", module => module.DefineType(type.FullName!, TypeAttributes.Public).CreateType());
            Save(folder, "Written", module => WriteUser(module, [type]));
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll")), other = library.Open(Path.Combine(folder, "Library.dll"));
            var token = (TypeReferenceHandle)Named(read, type.FullName!).First();
            // An instruction has no other name for it.
            Assert.Equal(type.FullName, read.Types.GetTypeFromReference(read.Metadata, token, 0).Text);
            if (type == typeof(decimal)) Assert.Equal(type.FullName, read.Types.GetTypeFromReference(read.Metadata, token, kind).Text);
            else Assert.Equal($"a signature with {type.FullName} in place of its short form", Assert.Throws<NotModeledException>(() => read.Types.GetTypeFromReference(read.Metadata, token, kind)).Construct);
            Assert.True(other.TryFindType(type.FullName!, out TypeDefinitionHandle own));
            Assert.Equal(type.FullName, other.Types.GetTypeFromDefinition(other.Metadata, own, kind).Text);
        });

    /// <summary>
    /// A class has moved here from a library, and this assembly still names its field as one of that library, which sends .NET back to here. When its file is missing, the field counts as used all the same.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_field_that_is_named_by_way_of_another_library_is_seen(bool isThere)
        => InAFolder(folder =>
        {
            FieldInfo[] named = [];
            Save(folder, "Library", module =>
            {
                TypeBuilder bag = module.DefineType("Bag", TypeAttributes.Public);
                named = [bag.DefineField("N", typeof(int), FieldAttributes.Public), bag.DefineField("Other", typeof(int), FieldAttributes.Public)];
                bag.CreateType();
            });
            Save(folder, "Written", module =>
            {
                TypeBuilder bag = module.DefineType("Bag", TypeAttributes.Public);
                bag.DefineField("N", typeof(int), FieldAttributes.Public);
                bag.CreateType();
                TypeBuilder user = module.DefineType("User", OnlyShared);
                foreach (FieldInfo field in named)
                {
                    ILGenerator code = user.DefineMethod("Of" + field.Name, Shared, typeof(int).MakeByRefType(), [field.DeclaringType!]).GetILGenerator();
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldflda, field);
                    code.Emit(OpCodes.Ret);
                }
                user.CreateType();
            });
            if (isThere) SaveMoving(folder, "Library", "Written", "Bag");
            else File.Delete(Path.Combine(folder, "Library.dll"));
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            // The class here has no field `Other`. When the library says that it is this class, the file is damaged.
            if (isThere) Assert.Equal("the missing field Bag.Other", Assert.Throws<NotModeledException>(() => read.ReferredFields).Construct);
            else Assert.Equal("N", read.Metadata.GetString(read.Metadata.GetFieldDefinition(Assert.Single(read.ReferredFields)).Name));
        });

    /// <summary>One program can have two libraries with a method of one name, and one of them has been read for an earlier claim. What is asked now is about the other one.</summary>
    [Fact]
    public void A_claim_is_about_the_library_that_it_names()
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                TypeBuilder integers = module.DefineType("Diesis.Samples.Integers", OnlyShared);
                ILGenerator code = integers.DefineMethod("Sign", Shared, typeof(int), [typeof(int)]).GetILGenerator();
                code.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
                code.Emit(OpCodes.Ret);
                integers.CreateType();
            });
            var context = LoadedCopies.New("twins");
            (string states, string print) = CodeProofsTests.Agreed("Claims.sign_is_one_of_three");
            Type right = context.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true)).GetType("Diesis.Samples.Integers")!, wrong = context.LoadFromAssemblyPath(Path.Combine(folder, "Written.dll")).GetType("Diesis.Samples.Integers")!;
            foreach ((Type about, ClaimStatus expected) in new[] { (right, ClaimStatus.Proved), (wrong, ClaimStatus.CodeChanged), (right, ClaimStatus.Proved) })
            {
                ClaimResult result = CodeProofsTests.Proofs.Check(new CodeClaim { Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, AboutTypes = [about] });
                Assert.True(result.Status == expected, result.Message);
            }
            Assert.Equal(9, wrong.GetMethod("Sign")!.Invoke(null, [1]));
        }, isLoadedFrom: true);

    private const string SignTheorem = "Claims.sign_is_one_of_three";

    /// <summary>
    /// A type has two methods <c>Sign</c>, so that no model has that name alone, and it refers to a library that has one. What is proved about that one says nothing about this type. And with two such libraries nobody knows which
    /// one is meant. That must not depend on which of them was read for an earlier claim.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_claim_about_a_type_is_not_proved_by_another_library(bool isThereTwice)
        => InAFolder(folder =>
        {
            var signs = new List<MethodInfo> { CodeProofsTests.Sample("Integers").GetMethod("Sign")! };
            Save(folder, "Second", module => signs.Add(WriteSigns(module, [typeof(int)], [])));
            Save(folder, "Written", module => WriteSigns(module, [typeof(int), typeof(long)], isThereTwice ? signs : signs[..1]));
            InDotnet(folder, "Written", assembly =>
            {
                (string states, string print) = CodeProofsTests.Agreed(SignTheorem);
                Type wrong = assembly.GetType("Diesis.Samples.Integers")!, second = AssemblyLoadContext.GetLoadContext(assembly)!.LoadFromAssemblyPath(Path.Combine(folder, "Second.dll")).GetType("Diesis.Samples.Integers")!;
                CodeProofs proofs = CodeProofsTests.OpenAgain();
                // The types that were asked about before this one.
                foreach (Type about in (Type[])[wrong, CodeProofsTests.Sample("Integers"), wrong, second, wrong])
                {
                    ClaimResult result = proofs.Check(new CodeClaim { Theorem = SignTheorem, States = states, Fingerprint = print, AboutTypes = [about] });
                    Assert.True(result.Status == (about == CodeProofsTests.Sample("Integers") ? ClaimStatus.Proved : ClaimStatus.CodeChanged), result.Message);
                    if (about == wrong) Assert.Contains(isThereTwice ? "two methods with one name in Lean" : "That one is in Diesis.Samples, and the test names the type Diesis.Samples.Integers of Written.", result.Message, StringComparison.Ordinal);
                }
                Assert.Equal(9, wrong.GetMethod("Sign", [typeof(int)])!.Invoke(null, [1]));
            }, isFromFile: true);
        }, isLoadedFrom: true);

    // Integers.Sign(x) => 9 for some types of x, in an assembly that refers to some methods.
    private static MethodBuilder WriteSigns(ModuleBuilder module, Type[] types, IReadOnlyList<MethodInfo> uses)
    {
        TypeBuilder integers = module.DefineType("Diesis.Samples.Integers", OnlyShared);
        MethodBuilder? sign = null;
        foreach (Type type in types)
        {
            ILGenerator code = (sign = integers.DefineMethod("Sign", Shared, typeof(int), [type])).GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
            code.Emit(OpCodes.Ret);
        }
        ILGenerator user = integers.DefineMethod("Use", Shared, typeof(void), []).GetILGenerator();
        foreach (MethodInfo use in uses)
        {
            user.Emit(OpCodes.Ldc_I4_1);
            user.Emit(OpCodes.Call, use);
            user.Emit(OpCodes.Pop);
        }
        user.Emit(OpCodes.Ret);
        integers.CreateType();
        return sign!;
    }

    /// <summary>A theorem about an object says nothing about a field that its structure leaves out, or about a static one. An old test that reads such a field has something of its own to say.</summary>
    [Theory]
    [InlineData("Owner", false)]
    [InlineData("Total", true)]
    public void An_old_test_that_reads_a_field_without_a_model_stays(string name, bool isCovered)
        => InAFolder(folder =>
        {
            const string Theorem = "Claims.register_begins_with_nothing";
            Type register = CodeProofsTests.Sample("Register");
            Save(folder, "OldOf" + name, module =>
            {
                TypeBuilder old = module.DefineType("Old", OnlyShared);
                ILGenerator code = old.DefineMethod("Test", Shared, typeof(void), [typeof(string)]).GetILGenerator();
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Ldfld, register.GetField(isCovered ? "_total" : name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ret);
                old.CreateType();
            });
            InDotnet(folder, "OldOf" + name, assembly =>
            {
                (string states, string print) = CodeProofsTests.Agreed(Theorem, register);
                ClaimResult result = CodeProofsTests.Proofs.Check(new CodeClaim
                {
                    Theorem = Theorem, States = states, Fingerprint = print, AboutTypes = [register], Otherwise = assembly.GetType("Old")!.GetMethod("Test")!.CreateDelegate<Action<string>>(),
                });
                if (isCovered) Assert.True(result.Status == ClaimStatus.Proved, result.Message);
                else Assert.Equal([$"the field Diesis.Samples.Register.{name}"], CodeProofsTests.LeftOut(result));
            }, isFromFile: true);
        }, isLoadedFrom: true);

    /// <summary>The theorem speaks about the fields of a struct, and the old test reads one of a struct with this name in another library.</summary>
    [Fact]
    public void An_old_test_that_reads_a_type_with_the_name_of_the_proved_one_stays()
        => InAFolder(folder =>
        {
            FieldInfo? field = null;
            Save(folder, "Written", module =>
            {
                TypeBuilder payment = module.DefineType("Diesis.Samples.Payment", OnlyShared);
                field = payment.DefineField("Last", typeof(int), FieldAttributes.Public | FieldAttributes.Static);
                payment.CreateType();
            });
            Save(folder, "Old", module =>
            {
                TypeBuilder old = module.DefineType("Old", OnlyShared);
                ILGenerator code = old.DefineMethod("Test", Shared, typeof(void), [typeof(string)]).GetILGenerator();
                code.Emit(OpCodes.Ldsfld, field!);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ret);
                old.CreateType();
            });
            InDotnet(folder, "Old", assembly =>
            {
                const string Theorem = "Claims.payments_add_in_any_order";
                MethodInfo plus = CodeProofsTests.Sample("Payment").GetMethod("Plus")!;
                (string states, string print) = CodeProofsTests.Agreed(Theorem, CodeProofsTests.Sample("Payment"));
                ClaimResult result = CodeProofsTests.Proofs.Check(new CodeClaim
                {
                    Theorem = Theorem, States = states, Fingerprint = print, AboutTypes = [CodeProofsTests.Sample("Payment")], Otherwise = assembly.GetType("Old")!.GetMethod("Test")!.CreateDelegate<Action<string>>(),
                });
                Assert.NotNull(plus);
                Assert.Equal(["the field Diesis.Samples.Payment.Last"], CodeProofsTests.LeftOut(result));
            }, isFromFile: true);
        }, isLoadedFrom: true);

    /// <summary>What the compiler writes calls a method that a person has written, and nobody can tell which one, since a library is missing. The old test needs it all the same.</summary>
    [Fact]
    public void An_old_test_uses_what_nobody_can_name()
        => InAFolder(folder =>
        {
            Type? kind = null;
            MethodInfo? asked = null, hidden = null;
            Save(folder, "Library", module => kind = module.DefineType("Kind", TypeAttributes.Public).CreateType());
            Save(folder, "Other", module =>
            {
                TypeBuilder type = module.DefineType("Other", OnlyShared);
                ILGenerator code = (ILGenerator)((MethodBuilder)(asked = type.DefineMethod("Of", Shared, typeof(void), [kind!]))).GetILGenerator();
                code.Emit(OpCodes.Ret);
                type.CreateType();
            });
            Save(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Project", OnlyShared);
                MethodBuilder made = type.DefineMethod("<Of>made", Shared, typeof(void), []);
                made.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
                ILGenerator code = made.GetILGenerator();
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Call, asked!);
                code.Emit(OpCodes.Ret);
                hidden = made;
                type.CreateType();
            });
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                ILGenerator code = user.DefineMethod("Use", Shared, typeof(void), []).GetILGenerator();
                code.Emit(OpCodes.Call, hidden!);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            for (int round = 0; round < 2; round++)
            {
                bool isThere = round == 0;
                if (!isThere) File.Delete(Path.Combine(folder, "Library.dll"));
                using CodeLibrary library = Open(folder, "Written");
                CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll"));
                CilMethod test = Assert.Single(CodeModels.Find(own, "User.Use"));
                CodeUse use = Assert.Single(ReplacedTest.Read(own, [test.Handle], [], static name => name is "Project" or "Other", []));
                Assert.Equal((isThere ? "Other.Of(Kind)" : "Other.Of", isThere), (use.Text, use.Refusal is null));
                // Whoever sets the type `Project` apart does not speak of this one.
                Assert.NotEqual("Project, Project", use.Owner);
            }
        });

    /// <summary>
    /// Properties without a body need no mention in a claim that speaks about their object. But no theorem says what a method did to one whose field has no place in the structure of its object, or to a <c>static</c> one. And
    /// what the compiler writes can hand on a method of a person, or leave with a jump into it.
    /// </summary>
    [Theory]
    [InlineData("a property", "Project.get_Kept()", true)]
    [InlineData("a property with an object", "Project.get_Kept()", false)]
    [InlineData("a static property", "Project.get_Kept()", false)]
    [InlineData("a delegate", "Project.Written()", false)]
    [InlineData("a jump", "Project.Written()", false)]
    public void An_old_test_that_uses_what_no_theorem_speaks_about_stays(string kind, string named, bool isInStructure)
        => InAFolder(folder =>
        {
            MethodInfo? used = null;
            bool isStatic = kind == "a static property", isProperty = kind.EndsWith("property", StringComparison.Ordinal) || kind.EndsWith("object", StringComparison.Ordinal);
            Save(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Project", TypeAttributes.Public);
                Type held = kind == "a property with an object" ? typeof(object) : typeof(int);
                FieldBuilder field = type.DefineField("<Kept>k__BackingField", held, isStatic ? FieldAttributes.Private | FieldAttributes.Static : FieldAttributes.Private);
                MethodBuilder written = type.DefineMethod("Written", Shared, typeof(void), []);
                written.GetILGenerator().Emit(OpCodes.Ret);
                MethodBuilder made = type.DefineMethod(isProperty ? "get_Kept" : "<Use>made", isProperty && !isStatic ? MethodAttributes.Public : Shared, isProperty ? held : typeof(void), []);
                made.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
                ILGenerator code = made.GetILGenerator();
                switch (kind)
                {
                    case "a delegate":
                        code.Emit(OpCodes.Ldftn, written);
                        code.Emit(OpCodes.Pop);
                        break;
                    case "a jump":
                        code.Emit(OpCodes.Jmp, written);
                        break;
                    case "a static property":
                        code.Emit(OpCodes.Ldsfld, field);
                        break;
                    default:
                        code.Emit(OpCodes.Ldarg_0);
                        code.Emit(OpCodes.Ldfld, field);
                        break;
                }
                code.Emit(OpCodes.Ret);
                used = made;
                type.CreateType();
            });
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                ILGenerator code = user.DefineMethod("Use", Shared, typeof(void), []).GetILGenerator();
                if (!used!.IsStatic) code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Call, used);
                if (isProperty) code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll"));
            CilMethod test = Assert.Single(CodeModels.Find(own, "User.Use"));
            CodeUse[] uses = [.. ReplacedTest.Read(own, [test.Handle], [], static name => name == "Project", [])];
            // Nobody follows a jump any further.
            Assert.Equal(kind == "a jump" ? [named, "what Project.<Use>made() calls"] : [named], uses.Select(static u => u.Text));
            CodeUse use = uses[0];
            CodeAssembly project = library.Open(Path.Combine(folder, "Project.dll"));
            Assert.True(project.TryFindType("Project", out TypeDefinitionHandle found));
            Assert.Equal((isInStructure, isProperty && !isInStructure), (use.IsIn(CodeTypes.RecordOf(project, found, [])), use.HasNoStructure));
        });

    /// <summary>
    /// A generic type has a structure for each type argument, and a theorem about one of them says nothing about another one. In code for every type nobody can tell which one it is, so no theorem counts. The structure for one
    /// type argument can leave a field out that the one for another has.
    /// </summary>
    [Theory]
    [InlineData("int", true, false)]
    [InlineData("string", false, true)]
    [InlineData("every type", false, false)]
    public void An_old_test_can_use_a_property_of_a_generic_type(string of, bool isAboutNumbers, bool isAboutTexts)
        => InAFolder(folder =>
        {
            string samples = Path.Combine(folder, "Diesis.Samples.dll");
            File.Copy(CompiledCodeSupport.Samples(true), samples);
            Type kept = Nested("Kept`1"), wrap = Nested("Wrap`1");
            string[] tests = ["Property", "Equal", "Field", "Type"];
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                foreach (string name in tests)
                {
                    MethodBuilder test = user.DefineMethod(name, Shared);
                    Type argument = of == "int" ? typeof(int) : of == "string" ? typeof(string) : test.DefineGenericParameters("U")[0], keptOf = kept.MakeGenericType(argument), wrapOf = wrap.MakeGenericType(argument);
                    test.SetReturnType(typeof(void));
                    ILGenerator code = test.GetILGenerator();
                    switch (name)
                    {
                        case "Property":
                            code.Emit(OpCodes.Ldnull);
                            code.Emit(OpCodes.Call, MethodOf(keptOf, kept, "get_Value"));
                            break;
                        case "Equal":
                            code.Emit(OpCodes.Ldnull);
                            code.Emit(OpCodes.Ldnull);
                            code.Emit(OpCodes.Call, MethodOf(keptOf, kept, "op_Equality"));
                            break;
                        case "Field":
                            code.Emit(OpCodes.Ldloc, code.DeclareLocal(wrapOf));
                            code.Emit(OpCodes.Ldfld, of == "every type" ? TypeBuilder.GetField(wrapOf, wrap.GetField("Field")!) : wrapOf.GetField("Field")!);
                            break;
                        default:
                            code.Emit(OpCodes.Ldtoken, keptOf);
                            break;
                    }
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ret);
                }
                user.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll")), read = library.Open(samples);
            foreach (string name in tests)
            {
                MethodDefinitionHandle test = own.Metadata.MethodDefinitions.Single(m => own.Metadata.StringComparer.Equals(own.Metadata.GetMethodDefinition(m).Name, name));
                CodeUse[] uses = [.. ReplacedTest.Read(own, [test], [], static name => name == "Diesis.Samples", [])];
                Assert.NotEmpty(uses);
                Assert.All(uses, static u => Assert.False(u.HasNoStructure));
                Assert.Equal((name, isAboutNumbers, isAboutTexts), (name, uses.All(IsAbout(name, PrimitiveTypeCode.Int32)), uses.All(IsAbout(name, PrimitiveTypeCode.String))));
            }

            Func<CodeUse, bool> IsAbout(string name, PrimitiveTypeCode argument)
            {
                Assert.True(read.TryFindType("Diesis.Samples.NullWays." + (name == "Field" ? "Wrap`1" : "Kept`1"), out TypeDefinitionHandle type));
                return CodeTypes.RecordOf(read, type, [read.Types.GetPrimitiveType(argument)]) is var structure ? u => u.IsIn(structure) : throw new InvalidOperationException();
            }

            MethodInfo MethodOf(Type type, Type generic, string name) => of == "every type" ? TypeBuilder.GetMethod(type, generic.GetMethod(name)!) : type.GetMethod(name)!;

            static Type Nested(string name) => CodeProofsTests.Sample("NullWays").GetNestedType(name, BindingFlags.NonPublic)!;
        });

    /// <summary>
    /// A call by way of an interface, or of a method that .NET declares, does not say of which type the object is. The types that the test names do, each with its type arguments: a theorem about one of them says nothing about
    /// the others.
    /// </summary>
    [Theory]
    [InlineData("KeptNumber", "NullWays.Keeps`1", "int")]
    [InlineData("KeptText", "NullWays.Keeps`1", "string")]
    [InlineData("KeptAction", "NullWays.Keeps`1", "")]
    [InlineData("HashOfANumber", "Line`1", "int")]
    [InlineData("HashOfAText", "Line`1", "string")]
    [InlineData("AreEqualNumbers", "Sheet`1", "int")]
    [InlineData("AreEqualTexts", "Sheet`1", "string")]
    [InlineData("IsThePageOfANumber", "Page`1", "int")]
    [InlineData("IsThePageOfAText", "Page`1", "string")]
    public void An_old_test_calls_a_method_of_the_type_with_the_type_arguments_that_it_names(string name, string type, string isAbout)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string tests = CompiledCodeSupport.OldTests(optimized);
            using CodeLibrary library = CodeLibrary.Beside(tests);
            CodeAssembly own = library.Open(tests), read = library.Open(CompiledCodeSupport.Samples(optimized));
            CodeUse[] uses = [.. ReplacedTest.Read(own, [Assert.Single(CodeModels.Find(own, "Diesis.Samples.OldTests.TypeArguments." + name)).Handle], [], static n => n == "Diesis.Samples", [])];
            Assert.DoesNotContain(uses, static u => u.Text.Contains("IHas", StringComparison.Ordinal) || u.Text.Contains('!'));
            // What a person has written is named in the claim. This is what the compiler has written.
            uses = [.. uses.Where(static u => u.Fields is not null)];
            Assert.NotEmpty(uses);
            Assert.True(read.TryFindType("Diesis.Samples." + type, out TypeDefinitionHandle found));
            foreach ((string argument, PrimitiveTypeCode code) in new[] { ("int", PrimitiveTypeCode.Int32), ("string", PrimitiveTypeCode.String) })
            {
                ModelRecord structure = CodeTypes.RecordOf(read, found, [read.Types.GetPrimitiveType(code)]);
                Assert.All(uses, u => Assert.Equal((u.Text, argument, argument == isAbout), (u.Text, argument, u.IsIn(structure))));
            }
        }
    }

    /// <summary>What another type has in place of a method does not stand for it when the test gets an object of which nobody knows the type.</summary>
    [Fact]
    public void An_old_test_that_calls_a_method_of_an_unknown_object_needs_that_one()
    {
        foreach (bool optimized in new[] { true, false })
        {
            string tests = CompiledCodeSupport.OldTests(optimized);
            using CodeLibrary library = CodeLibrary.Beside(tests);
            CodeAssembly own = library.Open(tests);
            MethodDefinitionHandle test = Assert.Single(CodeModels.Find(own, "Diesis.Samples.OldTests.TypeArguments.OfAnUnknownObject")).Handle;
            Assert.Contains("Diesis.Samples.NullWays.IHas<int>.get_Value()", ReplacedTest.Read(own, [test], [], static n => n == "Diesis.Samples", []).Select(static u => u.Text));
        }
    }

    /// <summary>
    /// <c>Shop.Newest().ToString()</c> calls a method of .NET, which the type of the object has in a way of its own. Only the declaration of <c>Newest</c> says which type that is, or the one of a field, or of the test when it
    /// gets the object. The object can also be of a class below. A package can make one itself, when its method takes nothing but a method of the test that wants one.
    /// </summary>
    [Theory]
    [InlineData("a method")]
    [InlineData("a method for every type")]
    [InlineData("a method of a generic type")]
    [InlineData("a field")]
    [InlineData("a package")]
    [InlineData("the test")]
    public void An_old_test_uses_the_methods_of_an_object_that_it_gets(string from)
        => InAFolder(folder =>
        {
            Type? price = null, box = null, shop = null, package = null;
            Save(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Price", TypeAttributes.Public);
                WriteText(type);
                type.DefineDefaultConstructor(MethodAttributes.Public);
                price = type.CreateType();
                type = module.DefineType("Dear", TypeAttributes.Public, price);
                WriteText(type);
                type.CreateType();
                type = module.DefineType("Box`1", TypeAttributes.Public);
                type.DefineGenericParameters("T");
                WriteText(type);
                box = type.CreateType();
                type = module.DefineType(from == "a method of a generic type" ? "Shop`1" : "Shop", TypeAttributes.Public);
                Type? given = from == "a method of a generic type" ? type.DefineGenericParameters("T")[0] : null;
                MethodBuilder newest = type.DefineMethod("Newest", Shared);
                if (from == "a method for every type") given = newest.DefineGenericParameters("T")[0];
                newest.SetReturnType(given is null ? price : box.MakeGenericType(given));
                newest.GetILGenerator().Emit(OpCodes.Ldnull);
                newest.GetILGenerator().Emit(OpCodes.Ret);
                type.DefineField("Last", price, FieldAttributes.Public | FieldAttributes.Static);
                shop = type.CreateType();
            });
            Save(folder, "Package", module =>
            {
                TypeBuilder type = module.DefineType("Package", OnlyShared);
                MethodBuilder all = type.DefineMethod("ForAll", Shared);
                all.SetParameters(typeof(Action<>).MakeGenericType(all.DefineGenericParameters("T")));
                all.SetReturnType(typeof(void));
                all.GetILGenerator().Emit(OpCodes.Ret);
                package = type.CreateType();
            });
            Save(folder, "Written", module =>
            {
                TypeBuilder written = module.DefineType("User", OnlyShared);
                MethodBuilder user = written.DefineMethod("Use", Shared, typeof(void), from == "the test" ? [price!] : []);
                ILGenerator code = user.GetILGenerator();
                switch (from)
                {
                    case "a method":
                        code.Emit(OpCodes.Call, shop!.GetMethod("Newest")!);
                        break;
                    case "a method for every type":
                        code.Emit(OpCodes.Call, shop!.GetMethod("Newest")!.MakeGenericMethod(typeof(int)));
                        break;
                    case "a method of a generic type":
                        code.Emit(OpCodes.Call, TypeBuilder.GetMethod(shop!.MakeGenericType(typeof(int)), shop.GetMethod("Newest")!));
                        break;
                    case "a field":
                        code.Emit(OpCodes.Ldsfld, shop!.GetField("Last")!);
                        break;
                    case "a package":
                        MethodBuilder shown = written.DefineMethod("Show", Shared, typeof(void), [price!]);
                        // The code is only read. So nobody misses the delegate around the method.
                        code.Emit(OpCodes.Ldftn, shown);
                        code.Emit(OpCodes.Pop);
                        code.Emit(OpCodes.Ldnull);
                        code.Emit(OpCodes.Call, package!.GetMethod("ForAll")!.MakeGenericMethod(price!));
                        code.Emit(OpCodes.Ret);
                        code = shown.GetILGenerator();
                        code.Emit(OpCodes.Ldarg_0);
                        break;
                    default:
                        code.Emit(OpCodes.Ldarg_0);
                        break;
                }
                code.Emit(OpCodes.Callvirt, typeof(object).GetMethod("ToString")!);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ret);
                written.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll"));
            CodeUse[] uses = [.. ReplacedTest.Read(own, [Assert.Single(CodeModels.Find(own, "User.Use")).Handle], [], static name => name == "Project", [])];
            Assert.Equal(from.StartsWith("a method ", StringComparison.Ordinal) ? ["Box<int>.ToString()"] : ["Dear.ToString()", "Price.ToString()"],
                uses.Select(static u => u.Text).Where(static t => t.EndsWith(".ToString()", StringComparison.Ordinal)).Order(StringComparer.Ordinal));

            static void WriteText(TypeBuilder type)
            {
                ILGenerator code = type.DefineMethod("ToString", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(string), []).GetILGenerator();
                code.Emit(OpCodes.Ldstr, "5");
                code.Emit(OpCodes.Ret);
            }
        });

    /// <summary>
    /// The code of a test names the class of each object that it makes itself. Of one that comes from elsewhere only the declared type is known, and what it has in place of a method can be that of every class below. So a
    /// method without a body stays in the list, whatever other classes the test names, and a method with one brings those in its place along. An object that has been in a field or in .NET comes from elsewhere, too. So the
    /// method without a body goes only where the code that makes the object calls it.
    /// </summary>
    /// <remarks>The constructor of a delegate is not in the list, also when the project has the type: it has no code. And of more than thirty methods nobody reads the names.</remarks>
    [Theory]
    [InlineData("OfAMethod", Item, OneGift, NewGift, "Of(int)", OnePrice)]
    [InlineData("OfAField", Item, OneGift, NewGift, "First", OnePrice)]
    [InlineData("OfAFieldOfTheTest", Item, OneGift, NewGift, OnePrice)]
    [InlineData("OfAFieldThatAnotherOneFills", Item, OneGift, NewGift, "Take(int, Diesis.Samples.Given.IItem&)", OnePrice)]
    [InlineData("OfAListThatOthersFill", Item, OneGift, NewGift, OnePrice, "Price.ToString()")]
    [InlineData("OfAVariable", Item, OneGift, NewGift, "Take(int, Diesis.Samples.Given.IItem&)", OnePrice)]
    [InlineData("OfAnArray", Item, OneGift, NewGift, "Fill(Diesis.Samples.Given.IItem[])", OnePrice, "Price.ToString()")]
    [InlineData("OfAList", Item, OneGift, NewGift, "Filled(int)", OnePrice)]
    [InlineData("OfATask", Item, OneGift, NewGift, "Later(int)", OnePrice, "Price.ToString()")]
    [InlineData("OfADelegate", Item, OneGift, NewGift, "Each(int, System.Action<Diesis.Samples.Given.IItem>)", OnePrice)]
    [InlineData("OfADelegateOfTheProject", Item, OneGift, NewGift, "Ask(int, Diesis.Samples.Given.Question)", OnePrice)]
    [InlineData("OfAMethodThatTheProjectCalls", Item, OneGift, NewGift, "Show(int, Diesis.Samples.Given.Visitor)", "Visitor.new()", OnePrice)]
    [InlineData("OfACast", Item, OneGift, NewGift, "Anything(int)", OnePrice)]
    [InlineData("OfAQuestion", Item, OneGift, NewGift, "Anything(int)", OnePrice)]
    [InlineData("OfAMethodOfNet", Item, OneGift, NewGift, "Anything(int)", OnePrice, "an object that the test does not make, of the type System.Collections.IEnumerable")]
    [InlineData("OfCodeForEveryType", Item, OneGift, NewGift, "Same<!!0>(!!0)", OnePrice)]
    [InlineData("OfAnotherTypeArgument", "IHolds<int>.get_Content()", "Packed(int)", "Letter<string>.new(string)", "Parcel<string>.get_Content()", "Parcel<int>.get_Content()", "an object that the test does not make, of the type !0")]
    [InlineData("BesideOneForEveryType", "IHolds<int>.get_Content()", "Packed(int)", "IHolds<string>.get_Content()", "Parcel<int>.get_Content()", "Parcel<string>.get_Content()", "an object that the test does not make, of the type !0")]
    [InlineData("ThroughAHelperForEveryType", "IHolds<!!0>.get_Content()", "IHolds<string>.get_Content()", "Parcel<int>.get_Content()", "Parcel<string>.get_Content()", "an object that the test does not make, of the type !0")]
    [InlineData("TextOfOne", "Of(int)", "Price.ToString()")]
    [InlineData("TextOfTheLast", "Owner.Last()", "Owner.new()", "Seller.Last()", "Seller.new()", AnyText, AnyObject)]
    [InlineData("TextOfAnException", "Sell(int)", "SoldOutException.get_Message()")]
    [InlineData("ThroughAnInterfaceOfTheTest", "Fee.Cost()", "Fee.new()")]
    [InlineData("OfBoth", OneGift, NewGift, OnePrice, "Price.new(int)", "IItem.Cost()", "Price.ToString()")]
    [InlineData("OfAFieldThatTheTestFills", OneGift, NewGift, OnePrice, "Price.new(int)", "IItem.Cost()")]
    [InlineData("OfAFieldThatOthersRead", OneGift, NewGift, OnePrice, "Price.new(int)", "IItem.Cost()")]
    [InlineData("OfAnotherTypeArgumentThatFits", "ISource<object>.Next()", "Words.Next()", "Words.new()", AnyText, AnyObject)]
    [InlineData("OfAPair", "Coin.Equals(object)", "Coin.new(int)", "Coin.GetHashCode()")]
    [InlineData("OfACallWithItsOwnObject", "Show(int, Diesis.Samples.Given.Visitor)", "Visitor.new()")]
    public void An_old_test_uses_what_every_object_can_have_that_comes_from_elsewhere(string name, params string[] used)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string tests = CompiledCodeSupport.OldTests(optimized);
            using CodeLibrary library = CodeLibrary.Beside(tests);
            CodeAssembly own = library.Open(tests);
            MethodDefinitionHandle test = Assert.Single(CodeModels.Find(own, "Diesis.Samples.OldTests.UnknownObjects." + name)).Handle;
            IEnumerable<string> uses = ReplacedTest.Read(own, [test], [], static n => n == "Diesis.Samples", []).Select(static u => NumberOfMethods.Replace(u.Text.Replace("the field ", "", StringComparison.Ordinal).Replace("Diesis.Samples.Given.", "", StringComparison.Ordinal), "many"));
            Assert.Equal(used.Select(static u => u.Replace("Diesis.Samples.Given.", "", StringComparison.Ordinal)).Order(StringComparer.Ordinal), uses.Order(StringComparer.Ordinal));
        }
    }

    /// <summary>A method can lead from each type to one more. The list ends all the same, and where it does, nobody can tell the type any more.</summary>
    [Fact]
    public void What_an_old_test_uses_has_an_end()
    {
        string tests = CompiledCodeSupport.OldTests(true);
        using CodeLibrary library = CodeLibrary.Beside(tests);
        CodeAssembly own = library.Open(tests);
        string[] uses = UsesOf("UnknownObjects.OfRows");
        const string Row = "Diesis.Samples.Given.Row";
        Assert.Contains(Row + "<int>.Rows()", uses);
        Assert.Contains($"{Row}<{Row}<int>>.Count()", uses);
        Assert.InRange(uses.Length, 3, 30);
        // A method of the test that calls itself for one more type each time goes further.
        uses = UsesOf("BirthsOfObjects.OfRowsWithoutAnEnd");
        Assert.Contains("Diesis.Samples.Births.Row`1.Count()", uses);
        Assert.InRange(uses.Length, 3, 30);

        string[] UsesOf(string name) => [.. ReplacedTest.Read(own, [Assert.Single(CodeModels.Find(own, $"Diesis.Samples.OldTests.{name}")).Handle], [], static n => n == "Diesis.Samples", []).Select(static u => u.Text)];
    }

    private const string Item = "IItem.Cost()", OneGift = "Gift.Cost()", OnePrice = "Price.Cost()", NewGift = "Gift.new()", AnyObject = "an object that the test does not make, of the type object",
        AnyText = "System.Object.ToString() of an object that the test does not make, and many methods of the project can run there";

    [GeneratedRegex("(?<=, and )[0-9]+(?= methods )")]
    private static partial Regex NumberOfMethods { get; }

    /// <summary>The same for two type arguments that are written in one way: a theorem about the objects for one of them says nothing about those for the other one.</summary>
    [Fact]
    public void An_old_test_with_a_type_argument_stays_when_the_theorem_is_about_another_one_with_its_name()
        => InAFolder(folder =>
        {
            string samples = Path.Combine(folder, "Diesis.Samples.dll");
            File.Copy(CompiledCodeSupport.Samples(true), samples);
            Type kept = CodeProofsTests.Sample("NullWays").GetNestedType("Kept`1", BindingFlags.NonPublic)!, wrap = CodeProofsTests.Sample("NullWays").GetNestedType("Wrap`1", BindingFlags.NonPublic)!;
            var context = LoadedCopies.New("twins");
            var levels = new List<Type>();
            foreach ((string name, Type number) in s_twins)
            {
                Save(folder, name, module => module.DefineEnum("Twin.Level", TypeAttributes.Public, number).CreateType());
                levels.Add(CompiledCodeSupport.LoadCopy(context, Path.Combine(folder, name + ".dll")).GetType("Twin.Level")!);
            }
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                for (int k = 0; k < levels.Count; k++)
                {
                    Type keptOf = kept.MakeGenericType(levels[k]), wrapOf = wrap.MakeGenericType(levels[k]);
                    ILGenerator code = user.DefineMethod("Kept" + k, Shared, typeof(void), [keptOf]).GetILGenerator();
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Call, keptOf.GetMethod("get_Value")!);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldtoken, keptOf);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ret);
                    code = user.DefineMethod("Wrap" + k, Shared, typeof(void), [wrapOf]).GetILGenerator();
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldfld, wrapOf.GetField("Field")!);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ret);
                }
                user.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll")), read = library.Open(samples);
            foreach (string type in new List<string> { "Kept", "Wrap" })
            {
                Assert.True(read.TryFindType($"Diesis.Samples.NullWays.{type}`1", out TypeDefinitionHandle found));
                CilMethod[] tests = [.. Enumerable.Range(0, 2).Select(k => Assert.Single(CodeModels.Find(own, $"User.{type}{k}")))];
                ModelRecord[] structures = [.. tests.Select(t => CodeTypes.RecordOf(read, found, t.Signature.ParameterTypes[0].Arguments))];
                Assert.Equal(structures[0].Name, structures[1].Name);
                for (int k = 0; k < 2; k++)
                {
                    CodeUse[] uses = [.. ReplacedTest.Read(own, [tests[k].Handle], [], static name => name == "Diesis.Samples", [])];
                    Assert.Equal(type == "Kept" ? 2 : 1, uses.Length);
                    Assert.All(uses, u => Assert.True(u.IsIn(structures[k]) && !u.IsIn(structures[1 - k])));
                }
            }
        });

    /// <summary>A record without fields has nothing for a theorem to say, and still a test that compares two of them needs one that speaks about the type.</summary>
    [Fact]
    public void An_old_test_that_compares_records_without_fields_uses_their_type()
        => InAFolder(folder =>
        {
            var equals = new List<MethodInfo>();
            Save(folder, "Project", module =>
            {
                foreach (string name in new List<string> { "Empty", "Other" })
                {
                    TypeBuilder type = module.DefineType(name, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(ValueType));
                    foreach (string method in new List<string> { "op_Equality", "op_Inequality", "ToString" })
                    {
                        bool isText = method == "ToString";
                        MethodBuilder made = type.DefineMethod(method, isText ? MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig : Shared | MethodAttributes.SpecialName, isText ? typeof(string) : typeof(bool), isText ? [] : [type, type]);
                        made.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
                        ILGenerator code = made.GetILGenerator();
                        code.Emit(isText ? OpCodes.Ldnull : OpCodes.Ldc_I4_1);
                        code.Emit(OpCodes.Ret);
                        if (method == "op_Equality") equals.Add(made);
                    }
                    type.CreateType();
                }
            });
            Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", OnlyShared);
                ILGenerator code = user.DefineMethod("Use", Shared, typeof(void), []).GetILGenerator();
                LocalBuilder one = code.DeclareLocal(equals[0].DeclaringType!);
                code.Emit(OpCodes.Ldloc, one);
                code.Emit(OpCodes.Ldloc, one);
                code.Emit(OpCodes.Call, equals[0]);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll")), project = library.Open(Path.Combine(folder, "Project.dll"));
            CodeUse use = Assert.Single(ReplacedTest.Read(own, [Assert.Single(CodeModels.Find(own, "User.Use")).Handle], [], static name => name == "Project", []), static u => u.Text.Contains("op_Equality", StringComparison.Ordinal));
            Assert.Equal([true, false], new List<string> { "Empty", "Other" }.Select(name => project.TryFindType(name, out TypeDefinitionHandle type) && use.IsIn(CodeTypes.RecordOf(project, type, []))));
        });

    private readonly record struct Nothing;

    /// <summary>The same when the test runs: .NET says that the method of the record ran.</summary>
    [Theory]
    [InlineData("op_Equality")]
    [InlineData("ToString")]
    [InlineData("GetHashCode")]
    public void What_the_compiler_writes_for_a_record_without_fields_is_noted_when_it_runs(string name)
    {
        using var code = new LoadedCode();
        CodeUse use = Assert.IsType<CodeUse>(code.UseOf(typeof(Nothing).GetMethod(name)!));
        Assert.Equal(ReplacedTest.OwnerOf(typeof(Nothing)), use.Owner);
        Assert.Empty(use.Fields!);
    }

    private sealed record NothingAsAnObject;

    /// <summary>Only the methods of the record ask for its type, and they are noted themselves.</summary>
    [Fact]
    public void The_property_of_a_record_that_gives_its_type_is_not_noted()
    {
        using var code = new LoadedCode();
        Assert.Null(code.UseOf(typeof(NothingAsAnObject).GetProperty("EqualityContract", BindingFlags.NonPublic | BindingFlags.Instance)!.GetMethod!));
    }

    /// <summary><c>!=</c> of a record calls <c>==</c>, and that calls <c>Equals</c>. The last one that ran says what the others say, and is the one to name.</summary>
    [Theory]
    [InlineData("Equals", "op_Inequality", "op_Equality", "Equals")]
    [InlineData("op_Equality", "op_Inequality", "op_Equality")]
    [InlineData("op_Equality", "op_Equality")]
    [InlineData("op_Inequality Equals", "op_Inequality", "Equals")]
    public void What_the_compiler_writes_for_a_record_is_said_by_what_it_calls(string named, params string[] ran)
    {
        using var code = new LoadedCode();
        CodeUse[] uses = [.. ran.Select(r => code.UseOf(r == "Equals" ? typeof(Nothing).GetMethod(r, [typeof(Nothing)])! : typeof(Nothing).GetMethod(r)!)!)];
        Assert.Equal(named, string.Join(' ', ran.Where((_, i) => !uses[i].IsSaidByOthers(uses))));
    }

    /// <summary>A copy by <c>with</c> is made by a constructor of the record, which has the fields. So that one is noted, and not the method around it.</summary>
    [Fact]
    public void A_copy_of_a_record_is_noted_by_the_constructor_that_makes_it()
    {
        using var code = new LoadedCode();
        Type record = CodeProofsTests.Sample("ForATypeParameter").GetNestedType("Parity", BindingFlags.NonPublic)!;
        ConstructorInfo copies = record.GetConstructors(BindingFlags.NonPublic | BindingFlags.Instance).Single(c => c.GetParameters()[0].ParameterType == record);
        Assert.NotEmpty(Assert.IsType<CodeUse>(code.UseOf(copies)).Fields!);
        Assert.Null(code.UseOf(record.GetMethod("<Clone>$")!));
    }

    /// <summary>No compiler writes this. If each of the two were said by the other one, nobody would name any.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void Methods_that_call_each_other_in_a_circle_are_not_said_by_each_other(int count)
        => InAFolder(folder =>
        {
            Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Round", OnlyShared);
                MethodBuilder[] all = [.. Enumerable.Range(0, count).Select(k => type.DefineMethod("op_" + k, Shared | MethodAttributes.SpecialName, typeof(void), []))];
                for (int k = 0; k < count; k++)
                {
                    all[k].SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
                    ILGenerator code = all[k].GetILGenerator();
                    code.Emit(OpCodes.Call, all[(k + 1) % count]);
                    code.Emit(OpCodes.Ret);
                }
                type.CreateType();
            });
            using CodeLibrary library = Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll"));
            CodeUse[] uses = [.. Enumerable.Range(0, count).Select(k => ReplacedTest.UseOfFields(Assert.Single(CodeModels.Find(own, "Round.op_" + k)))!)];
            Assert.All(uses, u => Assert.True(u.Through.Count == 1 && !u.IsSaidByOthers(uses)));
        });

    // Is0(o) is `o is T`, for the first of some types, and so on.
    private static void WriteUser(ModuleBuilder module, Type[] asked)
    {
        TypeBuilder user = module.DefineType("User", OnlyShared);
        for (int i = 0; i < asked.Length; i++)
        {
            ILGenerator code = user.DefineMethod("Is" + i, Shared, typeof(bool), [typeof(object)]).GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Isinst, asked[i]);
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Cgt_Un);
            code.Emit(OpCodes.Ret);
        }
        user.CreateType();
    }

    /// <summary>What an assembly names of others under a name.</summary>
    private static IEnumerable<EntityHandle> Named(CodeAssembly assembly, string name) => assembly.Metadata.TypeReferences.Select(static t => (EntityHandle)t).Where(t => assembly.NameOf(t) == name);

    /// <summary>A library that says of a type that it stands in another one now.</summary>
    private static void SaveMoving(string folder, string name, string to, string type, int versions = 1)
    {
        var metadata = new MetadataBuilder();
        metadata.AddModule(0, metadata.GetOrAddString(name + ".dll"), metadata.GetOrAddGuid(Guid.NewGuid()), default, default);
        metadata.AddAssembly(metadata.GetOrAddString(name), new Version(0, 0, 0, 0), default, default, default, AssemblyHashAlgorithm.None);
        AssemblyReferenceHandle target = metadata.AddAssemblyReference(metadata.GetOrAddString(to), new Version(0, 0, 0, 0), default, default, default, default);
        for (int version = 1; version < versions; version++) metadata.AddAssemblyReference(metadata.GetOrAddString(to), new Version(version, 0, 0, 0), default, default, default, default);
        metadata.AddTypeDefinition(default, default, metadata.GetOrAddString("<Module>"), default, MetadataTokens.FieldDefinitionHandle(1), MetadataTokens.MethodDefinitionHandle(1));
        metadata.AddExportedType((TypeAttributes)0x200000, default, metadata.GetOrAddString(type), target, 0);
        var file = new BlobBuilder();
        new ManagedPEBuilder(new PEHeaderBuilder(imageCharacteristics: Characteristics.Dll), new MetadataRootBuilder(metadata), new BlobBuilder()).Serialize(file);
        File.WriteAllBytes(Path.Combine(folder, name + ".dll"), file.ToArray());
    }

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
            var context = LoadedCopies.New("twins");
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
        }, isLoadedFrom: true);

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
            else Assert.Equal("a value of another type than its variable", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Cast")).Construct);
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

    internal static void Save(string folder, string name, Action<ModuleBuilder> write) => Save(folder, new AssemblyName(name), write);

    /// <param name="folder">Where the file gets.</param>
    /// <param name="name">Its name, and its key when it has one.</param>
    /// <param name="write">Writes the types.</param>
    /// <param name="version">The long version, which a build writes down with the state of its sources.</param>
    internal static void Save(string folder, AssemblyName name, Action<ModuleBuilder> write, string? version = null)
    {
        CustomAttributeBuilder[] marks = version is null ? [] : [new CustomAttributeBuilder(typeof(AssemblyInformationalVersionAttribute).GetConstructor([typeof(string)])!, [version])];
        var assembly = new PersistedAssemblyBuilder(name, typeof(object).Assembly, marks);
        write(assembly.DefineDynamicModule(name.Name!));
        assembly.Save(Path.Combine(folder, name.Name + ".dll"));
    }

    internal static CodeLibrary Open(string folder, string name) => CodeLibrary.Beside(Path.Combine(folder, name + ".dll"));

    /// <param name="then">What to do in a new folder, which is deleted afterwards.</param>
    /// <param name="isLoadedFrom">Whether a library is loaded from a file there, since somebody asks it for its file. Windows keeps that one until the process has ended, and so the folder stays in the one for temporary files.</param>
    internal static void InAFolder(Action<string> then, bool isLoadedFrom = false)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-twins-").FullName;
        try
        {
            then(folder);
            // Linux deletes a file that is loaded, and Windows does not. So this finds a test that would only fail there.
            if (OperatingSystem.IsLinux() && !isLoadedFrom) Assert.DoesNotContain(folder, File.ReadAllText("/proc/self/maps"), StringComparison.Ordinal);
        }
        finally
        {
            if (!(isLoadedFrom && OperatingSystem.IsWindows())) Directory.Delete(folder, recursive: true);
        }
    }

    /// <param name="folder">Where the files are.</param>
    /// <param name="name">Which one to load.</param>
    /// <param name="then">What to do with it.</param>
    /// <param name="isFromFile">Whether somebody asks the assemblies for their files.</param>
    internal static void InDotnet(string folder, string name, Action<Assembly> then, bool isFromFile = false)
    {
        var context = LoadedCopies.New("twins");
        context.Resolving += (own, wanted) => File.Exists(Path.Combine(folder, wanted.Name + ".dll")) ? Load(own, wanted.Name!) : null;
        then(Load(context, name));

        Assembly Load(AssemblyLoadContext into, string file)
            => Path.Combine(folder, file + ".dll") is var path && isFromFile ? into.LoadFromAssemblyPath(path) : CompiledCodeSupport.LoadCopy(into, path);
    }
}
