// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.Loader;

namespace System.Runtime.CompilerServices
{
    /// <summary>The runtime lets an assembly with this mark use the internal types of another one. It goes by the name of the mark alone.</summary>
    [AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)]
    public sealed class IgnoresAccessChecksToAttribute(string assemblyName) : Attribute
    {
        public string AssemblyName { get; } = assemblyName;
    }
}

namespace Diesis.Proving.Tests
{
    /// <summary>Gives code to the structs that nobody has written, so that .NET can run them. What they do hangs on how often somebody has asked, and a model knows nothing of it.</summary>
    public static class StandInCode
    {
        private static uint s_asked;
        private static object? s_kept;

        /// <summary>Begins anew. With the same number the same answers come.</summary>
        public static void Start(int seed) => (s_asked, s_kept) = ((uint)seed * 1000, null);

        /// <summary>A struct is given something. It keeps one of these things, and changes it later.</summary>
        public static void See(object? given)
        {
            if (++s_asked % 11 == 0) throw new InvalidOperationException();
            if (s_kept is int[] { Length: > 0 } numbers) numbers[0]++;
            if (s_kept is AnyClassSamples.Counter counter) counter.At++;
            if (given is int[] or AnyClassSamples.Counter) s_kept = given;
        }

        /// <summary>An answer, another one each time.</summary>
        public static T Give<T>() => ++s_asked % 13 == 0 ? throw new FormatException() : typeof(T).IsValueType || s_asked % 2 == 0 ? (T)new RealInputs(new Random((int)s_asked), typeof(StandInCode).Assembly).For(typeof(T))! : default!;

        public static void Change<T>(ref T place)
        {
            if (++s_asked % 3 != 0) place = Give<T>();
        }

        private static readonly string[] s_methods = [nameof(See), nameof(Give), nameof(Change)];

        /// <summary>Loads the structs that a library has written so far.</summary>
        /// <param name="library">The code with the structs.</param>
        /// <param name="seen">The names of the assemblies whose internal types they may use.</param>
        internal static void Load(CodeLibrary library, params string[] seen)
        {
            foreach (string name in library.StandIns.Names.ToArray())
            {
                Guid id = library.StandIns.Named(name)!.ModuleId;
                if (AssemblyLoadContext.Default.Assemblies.FirstOrDefault(a => a.GetName().Name == name) is { } known)
                {
                    if (known.ManifestModule.ModuleVersionId != id) throw new InvalidOperationException($"There is another {name}.");
                    continue;
                }
                bool isMarked = false;
                AssemblyLoadContext.Default.LoadFromStream(new MemoryStream(library.StandIns.FileOf(name, (file, signature) =>
                {
                    if (!isMarked) LetSee(file.Metadata, [.. seen, Here]);
                    isMarked = true;
                    return Write(file, signature);
                })!));
            }
        }

        private static string Here => typeof(StandInCode).Assembly.GetName().Name!;

        private static AssemblyReferenceHandle Home(MetadataBuilder metadata) => metadata.AddAssemblyReference(metadata.GetOrAddString(Here), new Version(0, 0, 0, 0), default, default, default, default);

        private static void LetSee(MetadataBuilder metadata, string[] assemblies)
        {
            Type mark = typeof(System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute);
            var make = new BlobBuilder();
            new BlobEncoder(make).MethodSignature(isInstanceMethod: true).Parameters(1, static result => result.Void(), static all => all.AddParameter().Type().String());
            MemberReferenceHandle constructor = metadata.AddMemberReference(metadata.AddTypeReference(Home(metadata), metadata.GetOrAddString(mark.Namespace!), metadata.GetOrAddString(mark.Name)), metadata.GetOrAddString(".ctor"), metadata.GetOrAddBlob(make));
            foreach (string assembly in assemblies.Distinct())
            {
                var value = new BlobBuilder();
                new BlobEncoder(value).CustomAttributeSignature(all => all.AddArgument().Scalar().Constant(assembly), static named => named.Count(0));
                metadata.AddCustomAttribute(EntityHandle.AssemblyDefinition, constructor, metadata.GetOrAddBlob(value));
            }
        }

        private static int Write(StandInFile file, MethodSignature<CilType> signature)
        {
            MetadataBuilder metadata = file.Metadata;
            TypeReferenceHandle own = metadata.AddTypeReference(Home(metadata), metadata.GetOrAddString(typeof(StandInCode).Namespace!), metadata.GetOrAddString(nameof(StandInCode)));
            var code = new InstructionEncoder(new BlobBuilder());
            int first = signature.Header.IsInstance ? 1 : 0;
            for (int i = 0; i < signature.ParameterTypes.Length; i++)
            {
                CilType type = signature.ParameterTypes[i];
                bool isPlace = type.IsPlace;
                // What is given with `in` nobody may change.
                if (isPlace && type.Modifier is not null) continue;
                if (isPlace) type = type.Element!;
                if (!IsPlain(type)) continue;
                code.LoadArgument(first + i);
                if (!isPlace)
                {
                    code.OpCode(ILOpCode.Box);
                    code.Token(Spec(type));
                }
                Call(isPlace ? nameof(Change) : nameof(See), isPlace ? type : null);
            }
            if (signature.ReturnType is var returns && !returns.Is(PrimitiveTypeCode.Void) && (returns.IsPlace || !IsPlain(returns)))
            {
                code.OpCode(ILOpCode.Ldnull);
                code.OpCode(ILOpCode.Throw);
            }
            else
            {
                if (!returns.Is(PrimitiveTypeCode.Void)) Call(nameof(Give), returns);
                code.OpCode(ILOpCode.Ret);
            }
            return file.Bodies.AddMethodBody(code);

            EntityHandle Spec(CilType type)
            {
                var blob = new BlobBuilder();
                file.Write(new BlobEncoder(blob).TypeSpecificationSignature(), type);
                return metadata.AddTypeSpecification(metadata.GetOrAddBlob(blob));
            }

            void Call(string name, CilType? of)
            {
                var blob = new BlobBuilder();
                new BlobEncoder(blob).MethodSignature(genericParameterCount: of is null ? 0 : 1).Parameters(name == nameof(Give) ? 0 : 1, result =>
                {
                    if (name == nameof(Give)) result.Type().GenericMethodTypeParameter(0);
                    else result.Void();
                }, all =>
                {
                    if (name == nameof(See)) all.AddParameter().Type().Object();
                    if (name == nameof(Change)) all.AddParameter().Type(isByRef: true).GenericMethodTypeParameter(0);
                });
                EntityHandle method = metadata.AddMemberReference(own, metadata.GetOrAddString(s_methods.Single(m => m == name)), metadata.GetOrAddBlob(blob));
                if (of is not null)
                {
                    var types = new BlobBuilder();
                    file.Write(new BlobEncoder(types).MethodSpecificationSignature(1).AddArgument(), of);
                    method = metadata.AddMethodSpecification(method, metadata.GetOrAddBlob(types));
                }
                code.OpCode(ILOpCode.Call);
                code.Token(method);
            }
        }

        /// <summary>Whether a value of the type can be put into an object.</summary>
        private static bool IsPlain(CilType type)
        {
            if (type.Text.EndsWith('*') || type.Modifier is not null) return false;
            if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return true;
            CilType declared = type.Element ?? type;
            (CodeAssembly assembly, TypeDefinitionHandle handle) = declared.Assembly!.Resolve(declared.Handle);
            return !CodeTypes.IsRefStruct(assembly, handle);
        }
    }
}
