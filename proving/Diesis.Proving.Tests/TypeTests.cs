// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests.TypeSamplesA
{
    internal sealed class SameName { }
}

namespace Diesis.Proving.Tests.TypeSamplesB
{
    internal sealed class SameName { }
}

namespace Diesis.Proving.Tests
{
    /// <summary>Methods exercising <c>typeof(T)</c> with a known answer. They are read in their compiled form.</summary>
    internal static class ProposedTypes
    {
        public enum ByteEnum : byte { First = 1 }
        public enum LongEnum : long { First = 1 }
        public struct PlainStruct { public int X { get; set; } }
        public ref struct RefOnlyStruct { public Span<byte> Bytes { get; set; } }
        public class BaseTypeA { }
        public sealed class DerivedTypeA : BaseTypeA { }
        public abstract class AbstractTypeA { }
        public static class StaticTypeA { }
        public interface IMarkerA { }
        public class GenericBase<T> { }
        public sealed class GenericDerived<T> : GenericBase<T> { }
        public sealed class Outer<T> { public sealed class Inner<U> { } public sealed class PlainInner { } }

        public sealed class WithStaticTypeField
        {
            private static readonly Type Kept = typeof(int);

            public static int Pure(int x) => x + 1;

            public static bool ReadsKept() => Kept == typeof(int);
        }

        private static int SizeOfType(Type type)
            => type == typeof(byte) || type == typeof(sbyte) ? 1
                : type == typeof(short) || type == typeof(ushort) ? 2
                : type == typeof(int) || type == typeof(uint) ? 4
                : type == typeof(long) || type == typeof(ulong) ? 8
                : 0;

        private static int OuterSizeHelper(Type type) => SizeOfType(type);

        private static int ConvertViaTypeCheck<T>(T value)
        {
            if (typeof(T) == typeof(byte)) return (byte)(object)value!;
            if (typeof(T) == typeof(sbyte)) return (sbyte)(object)value!;
            if (typeof(T) == typeof(short)) return (short)(object)value!;
            if (typeof(T) == typeof(int)) return (int)(object)value!;
            if (typeof(T) == typeof(bool)) return (bool)(object)value! ? 1 : 0;
            return -1;
        }

        public static int ConvertDispatch(int x)
            => ConvertViaTypeCheck((byte)x) + ConvertViaTypeCheck((sbyte)x) + ConvertViaTypeCheck((short)x)
                + ConvertViaTypeCheck(x) + ConvertViaTypeCheck((x & 1) == 0) + ConvertViaTypeCheck(1.5d);

        public static uint CheckedByteToUInt(byte b) => uint.CreateChecked(b);

        public static int PassedToHelper(int x)
            => OuterSizeHelper(typeof(byte)) + OuterSizeHelper(typeof(short)) + OuterSizeHelper(typeof(int))
                + OuterSizeHelper(typeof(long)) + OuterSizeHelper(typeof(string)) + x;

        public static int Comparisons(int x)
        {
            int mask = 0;
            if (typeof(int) == typeof(int)) mask |= 1;
            if (typeof(int) != typeof(long)) mask |= 2;
            if (typeof(int).Equals(typeof(int))) mask |= 4;
            if (typeof(int).Equals((object)typeof(int))) mask |= 8;
            if (object.Equals(typeof(int), typeof(int))) mask |= 16;
            if (object.ReferenceEquals(typeof(int), typeof(int))) mask |= 32;
            if (typeof(int) != null && !typeof(int).Equals((Type?)null)) mask |= 64;
            if (typeof(TypeSamplesA.SameName) != typeof(TypeSamplesB.SameName)) mask |= 128;
            if (typeof(int).TypeHandle.Equals(typeof(int).TypeHandle) && !typeof(int).TypeHandle.Equals(typeof(uint).TypeHandle) && Type.GetTypeFromHandle(typeof(int).TypeHandle) == typeof(int)) mask |= 256;
            Type? none = null;
            if (none == null && !(none != null)) mask |= 512;
            return mask + x;
        }

        private static int FlagsWithoutPrimitive(Type t)
            => (t.IsValueType ? 1 : 0)
                | (t.IsEnum ? 2 : 0)
                | (t.IsArray ? 8 : 0)
                | (t.IsSZArray ? 16 : 0)
                | (t.IsClass ? 32 : 0)
                | (t.IsInterface ? 64 : 0)
                | (t.IsAbstract ? 128 : 0)
                | (t.IsSealed ? 256 : 0)
                | (t.IsByRefLike ? 512 : 0)
                | (t.IsNested ? 1024 : 0)
                | (t.IsGenericType ? 2048 : 0)
                | (t.IsGenericTypeDefinition ? 4096 : 0)
                | (t.IsConstructedGenericType ? 8192 : 0)
                | (t.ContainsGenericParameters ? 16384 : 0)
                | (t.IsPointer ? 32768 : 0)
                | (t.IsByRef ? 65536 : 0);

        private static int FlagsOf(Type t)
            => FlagsWithoutPrimitive(t) | (t.IsPrimitive ? 4 : 0);

        public static int QueryEdgeTypes(int which) => which switch
        {
            0 => FlagsWithoutPrimitive(typeof(void)),
            1 => FlagsOf(typeof(bool)),
            2 => FlagsOf(typeof(int)),
            3 => FlagsOf(typeof(nint)),
            4 => FlagsOf(typeof(decimal)),
            5 => FlagsOf(typeof(string)),
            6 => FlagsOf(typeof(object)),
            7 => FlagsOf(typeof(ValueType)),
            8 => FlagsOf(typeof(Enum)),
            9 => FlagsOf(typeof(ByteEnum)),
            10 => FlagsOf(typeof(PlainStruct)),
            11 => FlagsOf(typeof(RefOnlyStruct)),
            12 => FlagsOf(typeof(int?)),
            13 => FlagsOf(typeof(Nullable<>)),
            14 => FlagsOf(typeof(DerivedTypeA)),
            15 => FlagsOf(typeof(AbstractTypeA)),
            16 => FlagsOf(typeof(StaticTypeA)),
            17 => FlagsOf(typeof(IMarkerA)),
            18 => FlagsOf(typeof(int[])),
            19 => FlagsOf(typeof(List<int>)),
            20 => FlagsOf(typeof(List<>)),
            21 => FlagsOf(typeof(List<int>[])),
            22 => FlagsOf(typeof(Span<byte>)),
            23 => FlagsOf(typeof(Outer<int>.Inner<string>)),
            24 => FlagsOf(typeof(Outer<>.PlainInner)),
            _ => FlagsOf(typeof(Outer<int>.PlainInner)),
        };

        public static int EnumAndGenericRelations(int which) => which switch
        {
            0 => SizeOfType(typeof(ByteEnum).GetEnumUnderlyingType()),
            1 => SizeOfType(typeof(LongEnum).GetEnumUnderlyingType()),
            2 => SizeOfType(typeof(int).GetEnumUnderlyingType()),
            3 => SizeOfType(typeof(Enum).GetEnumUnderlyingType()),
            4 => typeof(List<int>).GetGenericTypeDefinition() == typeof(List<>) ? 1 : 0,
            5 => typeof(List<>).GetGenericTypeDefinition() == typeof(List<>) ? 1 : 0,
            6 => typeof(int).GetGenericTypeDefinition() == typeof(List<>) ? 1 : 0,
            7 => SizeOfType(Nullable.GetUnderlyingType(typeof(int?))!),
            8 => Nullable.GetUnderlyingType(typeof(int)) == null ? 1 : 0,
            9 => Nullable.GetUnderlyingType(typeof(Nullable<>)) == null ? 1 : 0,
            10 => SizeOfType(Nullable.GetUnderlyingType(null!)!),
            11 => SizeOfType(typeof(int[]).GetElementType()!),
            12 => typeof(int).GetElementType() == null ? 1 : 0,
            13 => typeof(int).GetElementType()!.IsValueType ? 1 : 0,
            14 => typeof(int).BaseType == typeof(ValueType) ? 1 : 0,
            15 => typeof(ByteEnum).BaseType == typeof(Enum) ? 1 : 0,
            16 => typeof(int[]).BaseType == typeof(Array) ? 1 : 0,
            17 => typeof(object).BaseType == null && typeof(IMarkerA).BaseType == null ? 1 : 0,
            18 => typeof(DerivedTypeA).BaseType == typeof(BaseTypeA) ? 1 : 0,
            _ => typeof(GenericDerived<int>).BaseType == typeof(GenericBase<int>) ? 1 : 0,
        };

        public static int NamesAndTypeCodes(int which) => which switch
        {
            0 => typeof(int).Name == "Int32" && typeof(int).Namespace == "System" ? 1 : 0,
            1 => typeof(int[]).Name == "Int32[]" && typeof(int[]).Namespace == "System" ? 1 : 0,
            2 => typeof(List<int>).Name == "List`1" && typeof(List<int>).Namespace == "System.Collections.Generic" ? 1 : 0,
            3 => typeof(Outer<int>.Inner<string>).Name == "Inner`1" && typeof(Outer<int>.Inner<string>).Namespace == "Diesis.Proving.Tests" ? 1 : 0,
            4 => (int)Type.GetTypeCode(null),
            5 => (int)Type.GetTypeCode(typeof(ByteEnum)),
            6 => (int)Type.GetTypeCode(typeof(LongEnum)),
            7 => (int)Type.GetTypeCode(typeof(nint)),
            8 => (int)Type.GetTypeCode(typeof(decimal)),
            9 => (int)Type.GetTypeCode(typeof(DateTime)),
            10 => (int)Type.GetTypeCode(typeof(DBNull)),
            11 => (int)Type.GetTypeCode(typeof(string)),
            12 => (int)Type.GetTypeCode(typeof(int?)),
            13 => ((Type)null!).Name.Length,
            _ => typeof(GlobalNamespaceMarker).Namespace == null && typeof(GlobalNamespaceMarker).Name == nameof(GlobalNamespaceMarker) ? 1 : 0,
        };

        public static int KeptAcrossLoop(int count)
        {
            Type t = typeof(int);
            int sum = 0;
            for (int i = 0; i < count; i++)
                if (t == typeof(int) && t.IsValueType) sum += 1;
            return sum;
        }

        public static int StaticTypeClassStillWorks(int x) => WithStaticTypeField.Pure(x);

        // ---- claims for --propose ------------------------------------------------------------

        public static bool CheckedBytePreservesValue(byte b) => uint.CreateChecked(b) == b;

        public static bool EnumClassIsNotAValueType() => !typeof(Enum).IsValueType && !typeof(ValueType).IsValueType && typeof(ByteEnum).IsValueType;

        /// <summary>Wrong: System.Enum is a reference type, not a value type.</summary>
        public static bool WrongEnumIsValueType() => typeof(Enum).IsValueType;

        /// <summary>Wrong: GetEnumUnderlyingType throws ArgumentException on int.</summary>
        public static bool WrongUnderlyingOfInt() => typeof(int).GetEnumUnderlyingType() == typeof(int);

        private static int TakenOut<T>()
        {
            _ = (T)(object?)null!;
            return 1;
        }

        /// <summary>A <c>Memory</c> is a struct, so there is none in null. A class can be null.</summary>
        public static int NothingInABox(int n) => n switch
        {
            0 => TakenOut<Memory<int>>(),
            1 => TakenOut<ReadOnlyMemory<char>>(),
            2 => TakenOut<int>(),
            3 => TakenOut<ByteEnum>(),
            _ => TakenOut<int[]>(),
        };

        // ---- refused neighbours --------------------------------------------------------------

        public static bool UnknownTypeParameter(Type t) => t == typeof(int);

        public static Type ReturnsType() => typeof(int);

        public static bool ChoiceOfTwoTypes(bool flag)
        {
            Type t = flag ? typeof(int) : typeof(long);
            return t.IsValueType;
        }

        public static bool LoopChangesType(int count)
        {
            Type t = typeof(int);
            for (int i = 0; i < count; i++) t = typeof(long);
            return t.IsValueType;
        }

        public static bool DefaultHandle() => Type.GetTypeFromHandle(default) == null;

        public static long UnboxWrongType(int x) => (long)(object)x;

        public static byte UnboxEnumToUnderlying(ByteEnum e) => (byte)(object)e;

        public static int? UnboxNullable(int? x) => (int?)(object)x!;

        public static int UnboxUnknownObject(object o) => (int)o;

        public static bool UnsupportedTypeMethod() => typeof(int).IsAssignableFrom(typeof(int));

        public static bool OpenGenericBase() => typeof(GenericDerived<>).BaseType != null;

        public static bool MultiDimArray() => typeof(int[,]).IsArray;

        public static bool ReadsStaticTypeField() => WithStaticTypeField.ReadsKept();

        public static bool VoidIsPrimitiveDirect() => typeof(void).IsPrimitive;

        public static bool VoidIsPrimitiveLocal()
        {
            Type t = typeof(void);
            return t.IsPrimitive;
        }

        public static int VoidIsPrimitiveViaHelper() => FlagsOf(typeof(void));
    }

    /// <summary>Tests for <c>typeof(T)</c> with a known answer: exact agreement with .NET, refused neighbours, and proof checks.</summary>
    public class TypeTests
    {
        private static readonly string Here = typeof(ProposedTypes).Assembly.Location;

        [Theory]
        [InlineData(nameof(ProposedTypes.ConvertDispatch), 0)]
        [InlineData(nameof(ProposedTypes.PassedToHelper), 0)]
        [InlineData(nameof(ProposedTypes.Comparisons), 0)]
        [InlineData(nameof(ProposedTypes.QueryEdgeTypes), 0)]
        [InlineData(nameof(ProposedTypes.EnumAndGenericRelations), 5)]
        [InlineData(nameof(ProposedTypes.NamesAndTypeCodes), 1)]
        [InlineData(nameof(ProposedTypes.KeptAcrossLoop), 0)]
        [InlineData(nameof(ProposedTypes.StaticTypeClassStillWorks), 0)]
        [InlineData(nameof(ProposedTypes.NothingInABox), 4)]
        public void A_model_agrees_with_dotnet_on_every_edge(string method, int expectedThrows)
        {
            CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedTypes).FullName}.{method}");
            var runner = new ModelRunner(models);
            MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
            MethodBase compiled = typeof(ProposedTypes).GetMethod(method)!;
            int[] inputs = method switch
            {
                nameof(ProposedTypes.QueryEdgeTypes) => [.. Enumerable.Range(0, 26)],
                nameof(ProposedTypes.EnumAndGenericRelations) => [.. Enumerable.Range(0, 20)],
                nameof(ProposedTypes.NamesAndTypeCodes) => [.. Enumerable.Range(0, 15)],
                nameof(ProposedTypes.KeptAcrossLoop) => [-1, 0, 1, 5],
                nameof(ProposedTypes.NothingInABox) => [.. Enumerable.Range(0, 5)],
                _ => [int.MinValue, -129, -128, -1, 0, 1, 127, 128, 255, 256, 32767, 32768, int.MaxValue],
            };
            int thrown = 0;
            foreach (int input in inputs)
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [input], static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({input}): model {ends}, dotnet {exception ?? "returns"}");
                if (exception is not null) thrown++;
            }
            Assert.Equal(expectedThrows, thrown);
        }

        [Fact]
        public void Generic_number_conversion_with_typeof_agrees_with_dotnet()
        {
            CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedTypes).FullName}.{nameof(ProposedTypes.CheckedByteToUInt)}");
            var runner = new ModelRunner(models);
            MethodModel model = models.Methods.Single(m => m.Model.Method.Name == nameof(ProposedTypes.CheckedByteToUInt)).Model;
            MethodBase compiled = typeof(ProposedTypes).GetMethod(nameof(ProposedTypes.CheckedByteToUInt))!;
            foreach (byte b in (byte[])[0, 1, 42, 127, 128, 254, 255])
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [b], static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{b}: model {ends}, dotnet {exception ?? "returns"}");
            }
        }

        [Theory]
        [InlineData(nameof(ProposedTypes.UnknownTypeParameter))]
        [InlineData(nameof(ProposedTypes.ReturnsType), "a type object that is given back")]
        [InlineData(nameof(ProposedTypes.ChoiceOfTwoTypes), "a choice between objects")]
        [InlineData(nameof(ProposedTypes.LoopChangesType), "a loop that changes which array or object a variable has")]
        [InlineData(nameof(ProposedTypes.DefaultHandle))]
        [InlineData(nameof(ProposedTypes.UnboxWrongType), "the instruction unbox.any")]
        [InlineData(nameof(ProposedTypes.UnboxEnumToUnderlying), "the instruction unbox.any")]
        [InlineData(nameof(ProposedTypes.UnboxNullable), "the instruction unbox.any")]
        [InlineData(nameof(ProposedTypes.UnboxUnknownObject), "the instruction unbox.any")]
        [InlineData(nameof(ProposedTypes.UnsupportedTypeMethod))]
        [InlineData(nameof(ProposedTypes.OpenGenericBase))]
        [InlineData(nameof(ProposedTypes.MultiDimArray), "the instruction ldtoken")]
        [InlineData(nameof(ProposedTypes.ReadsStaticTypeField))]
        [InlineData(nameof(ProposedTypes.VoidIsPrimitiveDirect), "typeof(void).IsPrimitive, which .NET 10 and 11 constant-fold to true")]
        [InlineData(nameof(ProposedTypes.VoidIsPrimitiveLocal), "typeof(void).IsPrimitive, which .NET 10 and 11 constant-fold to true")]
        [InlineData(nameof(ProposedTypes.VoidIsPrimitiveViaHelper), "typeof(void).IsPrimitive, which .NET 10 and 11 constant-fold to true")]
        public void Unsupported_type_shapes_are_refused(string method, string? expectedConstruct = null)
        {
            using CodeLibrary library = CodeLibrary.Beside(Here);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(ProposedTypes).FullName}.{method}"));
            NotModeledException problem = Assert.Throws<NotModeledException>(() => new CodeModels().Add(found));
            if (expectedConstruct is not null) Assert.Equal(expectedConstruct, problem.Construct);
        }

        /// <summary>Nobody knows whether such a type is an enum or a struct, so neither "yes" nor "no" is an answer.</summary>
        [Theory]
        [InlineData(nameof(Type.IsEnum), true)]
        [InlineData(nameof(Type.IsValueType), true)]
        [InlineData(nameof(Type.IsClass), true)]
        [InlineData(nameof(Type.IsEnum), false)]
        [InlineData(nameof(Type.IsValueType), false)]
        [InlineData(nameof(Type.IsClass), false)]
        public void A_question_about_a_type_whose_base_type_is_not_found_is_refused(string question, bool isThere)
        {
            string folder = Directory.CreateTempSubdirectory("diesis-base-").FullName;
            try
            {
                var other = new PersistedAssemblyBuilder(new AssemblyName("Other"), typeof(object).Assembly);
                TypeBuilder above = other.DefineDynamicModule("Other").DefineType("Other.Above", TypeAttributes.Public);
                above.CreateType();
                if (isThere) other.Save(Path.Combine(folder, "Other.dll"));

                string path = Path.Combine(folder, "Written.dll");
                var assembly = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
                ModuleBuilder module = assembly.DefineDynamicModule("Written");
                TypeBuilder below = module.DefineType("Written.Below", TypeAttributes.Public, above), user = module.DefineType("Written.User", TypeAttributes.Public);
                ILGenerator code = user.DefineMethod("Ask", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), []).GetILGenerator();
                code.Emit(OpCodes.Ldtoken, below);
                code.Emit(OpCodes.Call, typeof(Type).GetMethod(nameof(Type.GetTypeFromHandle))!);
                code.Emit(OpCodes.Callvirt, typeof(Type).GetProperty(question)!.GetMethod!);
                code.Emit(OpCodes.Ret);
                below.CreateType();
                user.CreateType();
                assembly.Save(path);

                using CodeLibrary library = CodeLibrary.Beside(path);
                CilMethod ask = Assert.Single(CodeModels.Find(library.Open(path), "Written.User.Ask"));
                var models = new CodeModels();
                if (!isThere)
                {
                    Assert.Contains("Other", Assert.Throws<NotModeledException>(() => models.Add(ask)).Message, StringComparison.Ordinal);
                    return;
                }
                models.Add(ask);
                Assert.EndsWith(question == nameof(Type.IsClass) ? ".value true" : ".value false", models.Write().TrimEnd(), StringComparison.Ordinal);
            }
            finally
            {
                Directory.Delete(folder, recursive: true);
            }
        }

        [Fact]
        public void True_claims_are_proved_and_wrong_claims_are_refused()
        {
            string host = typeof(ProposedTypes).FullName!;
            Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedTypes.CheckedBytePreservesValue)}").Exit);
            Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedTypes.EnumClassIsNotAValueType)}").Exit);

            (int wrongEnumExit, string wrongEnumText) = ProposeTests.Propose($"{host}.{nameof(ProposedTypes.WrongEnumIsValueType)}");
            Assert.Equal(CheckExport.ExitRejected, wrongEnumExit);
            Assert.Contains("NO:", wrongEnumText, StringComparison.Ordinal);

            (int wrongUnderExit, string wrongUnderText) = ProposeTests.Propose($"{host}.{nameof(ProposedTypes.WrongUnderlyingOfInt)}");
            Assert.Equal(CheckExport.ExitRejected, wrongUnderExit);
            Assert.Contains("throws System.ArgumentException", wrongUnderText, StringComparison.Ordinal);
        }
    }
}

internal sealed class GlobalNamespaceMarker;
