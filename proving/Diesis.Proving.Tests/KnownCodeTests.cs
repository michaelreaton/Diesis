// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Linq.Expressions;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>What is known of .NET: methods that run nothing but what they are given. Each other one can run any method of a project.</summary>
public class KnownCodeTests
{
    private const BindingFlags Open = BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly;

    /// <summary>The public types of .NET, by their full names.</summary>
    private static readonly ILookup<string, Type> s_dotnet = Directory.GetFiles(Path.GetDirectoryName(typeof(object).Assembly.Location)!, "System.*.dll").Select(static f => Assembly.Load(new AssemblyName(Path.GetFileNameWithoutExtension(f))))
        .SelectMany(static a => a.GetExportedTypes()).Where(static t => !t.IsNested).ToLookup(static t => t.FullName!);

    private static OutsideCall Of(LoadedCode code, MethodBase method)
        => KnownCode.Of(new CilMethod(code.Read(method.DeclaringType!.Assembly), (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken)), isException: false);

    /// <summary>The name of a type or a method that .NET does not have would be there for nothing, and could be that of another one some day.</summary>
    [Fact]
    public void Each_name_in_the_list_is_one_of_NET()
    {
        Assert.All(KnownCode.All.Concat(KnownCode.Some.Keys), static name => Assert.True(s_dotnet.Contains(name), name));
        Assert.All(KnownCode.Some, static some => Assert.All(some.Value, name => Assert.Contains(s_dotnet[some.Key], t => t.GetMember(name, Open | BindingFlags.NonPublic).Length > 0)));
    }

    /// <summary>Whether the tests here look at all that the framework says of a type of .NET when it reads an old test. They go through these two lists.</summary>
    internal static bool LooksAt(string type) => KnownCode.All.Contains(type) || KnownCode.Some.ContainsKey(type);

    /// <summary>What the constructor of a test class may make without being named runs nothing but what it is given, like all types of the first list. And it is given numbers and texts alone: see <c>AsksACalendar</c>.</summary>
    [Fact]
    public void What_only_keeps_something_is_known() => Assert.All(AroundATest.OnlyKeep, static name => Assert.True(name == "System.Object" || KnownCode.All.Contains(name), name));

    /// <summary>
    /// Whoever gets a type, a member or an assembly can find code by it, and run that. So few methods in the list take one: these compare types, ask for their names, or read what stands in the file of an assembly. An <c>enum</c> has no
    /// code of its own.
    /// </summary>
    [Fact]
    public void No_known_method_gets_what_leads_to_other_code()
    {
        Type[] leads = [typeof(MemberInfo), typeof(IReflect), typeof(Assembly), typeof(Module), typeof(AssemblyName), typeof(AppDomain), typeof(Expression), typeof(Binder), typeof(ParameterInfo), typeof(RuntimeTypeHandle),
            typeof(RuntimeMethodHandle), typeof(RuntimeFieldHandle), typeof(IServiceProvider), typeof(AppContext)];
        using var code = new LoadedCode();
        var found = new SortedSet<string>(StringComparer.Ordinal);
        string[] harmless =
        [
            "System.Collections.ArrayList.ToArray", "System.Globalization.CompareInfo.GetCompareInfo", "System.Globalization.CultureInfo.GetFormat", "System.Globalization.DateTimeFormatInfo.GetFormat",
            "System.Globalization.NumberFormatInfo.GetFormat", "System.Nullable.GetUnderlyingType", "System.Reflection.Assembly.GetManifestResourceStream", "System.Runtime.CompilerServices.RuntimeHelpers.CreateSpan",
            "System.Runtime.CompilerServices.RuntimeHelpers.InitializeArray", "System.Type.GetTypeFromHandle", "System.Type.op_Equality", "System.Type.op_Inequality",
        ];
        int known = 0;
        foreach (Type type in KnownCode.All.Concat(KnownCode.Some.Keys).SelectMany(static n => s_dotnet[n]).Where(static t => t != typeof(Enum)))
        {
            foreach (MethodBase method in type.GetMembers(Open).OfType<MethodBase>())
            {
                if (Of(code, method) == OutsideCall.Unknown) continue;
                known++;
                if (method.GetParameters().SelectMany(static p => In(p.ParameterType)).Any(t => Array.Exists(leads, l => l.IsAssignableFrom(t)))) found.Add($"{type.FullName}.{method.Name}");
            }
        }
        Assert.InRange(known, 5000, 50000);
        Assert.Equal(harmless, found);

        static IEnumerable<Type> In(Type type) => type.HasElementType ? In(type.GetElementType()!) : type.IsGenericType ? type.GetGenericArguments().SelectMany(In).Prepend(type) : [type];
    }

    /// <summary>These run a method, an accessor or a constructor that they find by its name or by its type, or write to a field.</summary>
    [Fact]
    public void A_method_that_finds_other_code_is_not_known()
    {
        string[] names =
        [
            "System.Activator.CreateInstance", "System.Activator.CreateInstanceFrom", "System.AppDomain.CreateInstance", "System.AppDomain.CreateInstanceAndUnwrap", "System.AppDomain.CreateInstanceFrom",
            "System.AppDomain.CreateInstanceFromAndUnwrap", "System.AppDomain.ExecuteAssembly", "System.AppDomain.ExecuteAssemblyByName", "System.Array.Initialize", "System.ComponentModel.Design.Serialization.InstanceDescriptor.Invoke",
            "System.ComponentModel.EventDescriptor.AddEventHandler", "System.ComponentModel.EventDescriptor.RemoveEventHandler", "System.ComponentModel.PropertyDescriptor.CanResetValue",
            "System.ComponentModel.PropertyDescriptor.GetValue", "System.ComponentModel.PropertyDescriptor.ResetValue", "System.ComponentModel.PropertyDescriptor.SetValue",
            "System.ComponentModel.PropertyDescriptor.ShouldSerializeValue", "System.ComponentModel.TypeDescriptor.CreateInstance", "System.ComponentModel.TypeDescriptor.GetConverter", "System.Diagnostics.Process.Start",
            "System.Linq.Expressions.Expression`1.Compile", "System.Linq.Expressions.LambdaExpression.Compile", "System.Reflection.Assembly.CreateInstance", "System.Reflection.ConstructorInfo.Invoke",
            "System.Reflection.ConstructorInvoker.Invoke", "System.Reflection.CustomAttributeExtensions.GetCustomAttribute", "System.Reflection.CustomAttributeExtensions.GetCustomAttributes",
            "System.Reflection.Emit.DynamicMethod.Invoke", "System.Reflection.EventInfo.AddEventHandler", "System.Reflection.EventInfo.RemoveEventHandler", "System.Reflection.FieldInfo.GetValue",
            "System.Reflection.FieldInfo.GetValueDirect", "System.Reflection.FieldInfo.SetValue", "System.Reflection.FieldInfo.SetValueDirect", "System.Reflection.ICustomAttributeProvider.GetCustomAttributes",
            "System.Reflection.IReflect.InvokeMember", "System.Reflection.MemberInfo.GetCustomAttributes", "System.Reflection.MethodBase.Invoke", "System.Reflection.MethodInfo.CreateDelegate",
            "System.Reflection.MethodInvoker.Invoke", "System.Reflection.PropertyInfo.GetValue", "System.Reflection.PropertyInfo.SetValue", "System.Reflection.TypeDelegator.InvokeMember", "System.Attribute.GetCustomAttribute",
            "System.Attribute.GetCustomAttributes", "System.Delegate.CreateDelegate", "System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject",
            "System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor", "System.Runtime.CompilerServices.RuntimeHelpers.RunModuleConstructor", "System.Runtime.CompilerServices.Unsafe.As",
            "System.Runtime.InteropServices.Marshal.PtrToStructure", "System.Runtime.InteropServices.MemoryMarshal.CreateSpan", "System.Runtime.Serialization.DataContractSerializer.ReadObject",
            "System.Text.Json.JsonSerializer.Deserialize", "System.Text.Json.JsonSerializer.Serialize", "System.Threading.Tasks.Task.Start", "System.Threading.CancellationTokenSource.Cancel", "System.Type.InvokeMember",
            "System.Type.GetMethod", "System.Type.GetType", "System.Xml.Serialization.XmlSerializer.Deserialize",
        ];
        using var code = new LoadedCode();
        Assert.All(names, name =>
        {
            MethodBase[] all = [.. s_dotnet[name[..name.LastIndexOf('.')]].SelectMany(t => t.GetMember(name[(name.LastIndexOf('.') + 1)..], Open)).OfType<MethodBase>()];
            Assert.NotEmpty(all);
            Assert.All(all, method => Assert.Equal(OutsideCall.Unknown, Of(code, method)));
        });
        // An object says itself what text or number it is, and nobody asks here which object that is.
        foreach (MethodInfo method in typeof(Convert).GetMethods(Open))
            Assert.Equal(method.GetParameters().Any(static p => p.ParameterType == typeof(object)), Of(code, method) == OutsideCall.Unknown);
    }

    /// <summary>Everybody can call an assembly and a class as a test framework does. But only the framework has its key.</summary>
    [Fact]
    public void A_library_with_the_name_of_a_test_framework_is_not_known()
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo mine = null!, real = typeof(Assert).GetMethod("True", [typeof(bool)])!;
            TwinTypesTests.Save(folder, "xunit.assert", module =>
            {
                TypeBuilder type = module.DefineType("Xunit.Assert", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract);
                type.DefineMethod("True", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(bool)]).GetILGenerator().Emit(OpCodes.Ret);
                mine = type.CreateType().GetMethod("True")!;
            });
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract);
                ILGenerator code = type.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(void), []).GetILGenerator();
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Call, mine);
                code.Emit(OpCodes.Ret);
                type.CreateType();
            });
            using CodeLibrary library = TwinTypesTests.Open(folder, "Written");
            CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll"));
            IReadOnlyCollection<CodeUse> uses = ReplacedTest.Read(own, [Assert.Single(CodeModels.Find(own, "Tests.Use")).Handle], [], static _ => false, []);
            Assert.Equal("Xunit.Assert.True(bool), which can run any method of the project", Assert.Single(uses).Text);
            using var loaded = new LoadedCode();
            Assert.NotEqual(OutsideCall.Unknown, Of(loaded, real));
        });
}
