// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// What a model has for an object behind an interface: what its properties give. Which class the object has is not known, so nothing says that a property gives the same each time. A
/// theorem about such a method has to say it.
/// </summary>
internal static partial class CodeTypes
{
    /// <summary>
    /// The properties of an interface that can be read, its own first and then those of the interfaces that it asks for. One that gives an array or an object that can change is left out,
    /// because others may have the same one.
    /// </summary>
    private static ModelRecord InterfaceOf(CodeAssembly assembly, TypeDefinitionHandle handle, IReadOnlyList<CilType> arguments)
    {
        var fields = new List<ModelField>();
        var leftOut = new List<string>();
        var names = new HashSet<string>();
        foreach ((CodeAssembly home, TypeDefinitionHandle type, IReadOnlyList<CilType> of) in WithAskedFor(assembly, handle, arguments))
        {
            foreach ((string name, MethodDefinitionHandle getter, CilType gives, CilType declared) in PropertiesOf(home, type, of))
            {
                try
                {
                    if (home.Name == "System.Private.CoreLib") throw new NotModeledException("a property of an interface of .NET");
                    if (Reaches(gives, assembly, handle, ofInterface: true)) throw new NotModeledException("an object that can lead back here");
                    ModelType model = Of(gives);
                    if (model.IsReference || model.HasReferences) throw new NotModeledException("an array or object that can change");
                    string wish = LeanNames.Own(name);
                    if (ReservedNames.Contains(wish)) throw new NotModeledException("a name that is taken");
                    if (!names.Add(wish) && !names.Add(wish += "_of_" + LeanNames.Part(WithoutNumbers(home.NameOf(type))[(home.NameOf(type).LastIndexOf('.') + 1)..]))) throw new NotModeledException("a name that is taken");
                    int mark = model.CanBeNull ? MarkFor(home.SaidOfNull(getter), declared) : 0;
                    // Any class can stand behind the interface. So in code that says nothing, there is no reason why it is never null.
                    if (mark == 0 && model.CanBeNull && declared.Kind != CilTypeKind.Other) mark = 2;
                    fields.Add(new ModelField(wish, mark == 2 ? ModelType.OptionalOf(model) : model, gives) { Getter = (home, getter, CilContext.KeyOf(of)), IsReadOnly = true, IsNeverNull = mark == 1 });
                }
                catch (NotModeledException problem)
                {
                    leftOut.Add($"{name} ({problem.Construct})");
                }
            }
        }
        return new ModelRecord(LeanNames.OfType(assembly, handle, arguments), $"what the properties of `interface {TextOf(assembly.NameOf(handle), arguments)}` give", fields, leftOut)
        {
            Arguments = arguments,
            Definition = (assembly, handle),
            IsObject = true,
            IsFixed = true,
            IsInterface = true,
        };
    }

    /// <summary>An interface with all that it asks for, each once.</summary>
    private static List<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments)> WithAskedFor(CodeAssembly assembly, TypeDefinitionHandle handle, IReadOnlyList<CilType> arguments)
    {
        var all = new List<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments)> { (assembly, handle, arguments) };
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle, string)> { (assembly, handle, CilContext.KeyOf(arguments)) };
        for (int i = 0; i < all.Count; i++)
        {
            (CodeAssembly from, TypeDefinitionHandle type, IReadOnlyList<CilType> of) = all[i];
            foreach (InterfaceImplementationHandle asked in from.Metadata.GetTypeDefinition(type).GetInterfaceImplementations())
            {
                CilType declared = CilMethod.TypeAt(from, from.Metadata.GetInterfaceImplementation(asked).Interface, new CilContext(of, []));
                CilType named = declared.Kind == CilTypeKind.Generic ? declared.Element! : declared;
                (CodeAssembly home, TypeDefinitionHandle found) = named.Assembly!.Resolve(named.Handle);
                if (seen.Add((home, found, CilContext.KeyOf(declared.Arguments)))) all.Add((home, found, declared.Arguments));
            }
        }
        return all;
    }

    /// <summary>The properties that every class behind an interface fills in its own way: with a getter, for each object, and without an index.</summary>
    private static IEnumerable<(string Name, MethodDefinitionHandle Getter, CilType Type, CilType Declared)> PropertiesOf(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments)
    {
        MetadataReader metadata = assembly.Metadata;
        foreach (PropertyDefinitionHandle handle in metadata.GetTypeDefinition(type).GetProperties())
        {
            PropertyDefinition property = metadata.GetPropertyDefinition(handle);
            MethodDefinitionHandle getter = property.GetAccessors().Getter;
            if (getter.IsNil || (metadata.GetMethodDefinition(getter).Attributes & (MethodAttributes.Static | MethodAttributes.Virtual | MethodAttributes.Final)) != MethodAttributes.Virtual) continue;
            MethodSignature<CilType> signature = property.DecodeSignature(assembly.Types, new CilContext(arguments, []));
            if (signature.ParameterTypes.IsEmpty) yield return (metadata.GetString(property.Name), getter, signature.ReturnType, property.DecodeSignature(assembly.Types, CilContext.None).ReturnType);
        }
    }

    /// <summary>What the code says about null at a field or property. For one whose type is a type parameter, "never null" says nothing about what stands for it.</summary>
    private static int MarkFor(int said, CilType declared) => said == 1 && declared.Kind == CilTypeKind.Other ? 0 : said;

    public static bool IsInterface(CodeAssembly assembly, TypeDefinitionHandle type) => (assembly.Metadata.GetTypeDefinition(type).Attributes & TypeAttributes.Interface) != 0;

    /// <summary>
    /// Whether a type is an interface with a model of its own, or has one as an element. A class does not get such a field: what a theorem says about an object of the class would then rest on
    /// what the class behind the interface does, also where the method never looks at it.
    /// </summary>
    private static bool HasInterface(CilType type)
    {
        if (type.Kind == CilTypeKind.Array) return HasInterface(type.Element!);
        if (type.Kind == CilTypeKind.Generic && (ElementOfList(type) ?? ElementOfSpan(type) ?? ElementOfMemory(type)) is { } element) return HasInterface(element);
        if (type.Kind == CilTypeKind.Generic && type.Element!.Text is Collections + "Dictionary`2" or Collections + "IDictionary`2" && IsOfNet(type.Element)) return HasInterface(type.Arguments[1]);
        CilType named = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        return named is { Kind: CilTypeKind.Named, Assembly: { } from } && from.Resolve(named.Handle) is var (assembly, handle) && IsInterface(assembly, handle);
    }
}
