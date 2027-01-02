// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Frozen;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Text;

namespace Diesis.Proving;

/// <summary>Which type a model has for a type of the code. What has none is refused by name.</summary>
internal static partial class CodeTypes
{
    /// <exception cref="NotModeledException">No model speaks about values of this type.</exception>
    public static ModelType Of(CilType type)
    {
        CilType number = Underlying(type);
        switch (number.Kind)
        {
            case CilTypeKind.Primitive:
                return number.Primitive switch
                {
                    PrimitiveTypeCode.Boolean => ModelType.Bool,
                    PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte => ModelType.Bits8,
                    PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 or PrimitiveTypeCode.Char => ModelType.Bits16,
                    PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 => ModelType.Bits32,
                    PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 => ModelType.Bits64,
                    PrimitiveTypeCode.Double => ModelType.Double,
                    PrimitiveTypeCode.Single => ModelType.Single,
                    PrimitiveTypeCode.String => ModelType.Characters,
                    _ => throw new NotModeledException($"the type {number.Text}"),
                };
            // No other type has an array as its model. `OperandTypes` asks the same question.
            case CilTypeKind.Array or CilTypeKind.Generic when IsArrayInModels(number):
                return ModelType.ArrayOf(PairOfDictionary(number) is var (key, value) ? ModelType.TupleOf([key.Is(PrimitiveTypeCode.String) ? ModelType.Text : Of(key), Of(value)]) : Of(ElementIn(number)));
            case CilTypeKind.Named when number.Text == "System.Decimal" && IsOfNet(number):
                return ModelType.Decimal;
            case CilTypeKind.Named when number.Text == "System.Numerics.BigInteger" && IsOfNet(number, "System.Runtime.Numerics"):
                return ModelType.BigInteger;
            case CilTypeKind.Named when number.Text is "System.Int128" or "System.UInt128" && IsOfNet(number):
                return ModelType.Bits128;
            case CilTypeKind.Named or CilTypeKind.Generic:
                CilType declared = number.Kind == CilTypeKind.Generic ? number.Element! : number;
                (CodeAssembly assembly, TypeDefinitionHandle handle) = declared.Assembly!.Resolve(declared.Handle);
                RequireFields(assembly, handle);
                ModelRecord record = RecordOf(assembly, handle, number.Arguments);
                return record is { IsInterface: true, Fields.Count: 0 } ? throw new NotModeledException("an interface") : ModelType.Of(record);
            default:
                throw new NotModeledException("a reference, a pointer or a type parameter");
        }
    }

    private const string Collections = "System.Collections.Generic.";

    /// <summary>
    /// The type of the elements when a type is one of .NET's lists, or an interface by which a method is given an array or a list to read from.
    /// </summary>
    public static CilType? ElementOfList(CilType type)
        => type.Kind == CilTypeKind.Generic && type.Element!.Text is Collections + "List`1" or Collections + "IReadOnlyList`1" or Collections + "IReadOnlyCollection`1" or Collections + "IEnumerable`1"
            && IsOfNet(type.Element) ? type.Arguments[0] : null;

    /// <summary>The type of the elements of a <c>Span&lt;T&gt;</c> or <c>ReadOnlySpan&lt;T&gt;</c>.</summary>
    public static CilType? ElementOfSpan(CilType type)
        => type.Kind == CilTypeKind.Generic && type.Element!.Text is "System.Span`1" or "System.ReadOnlySpan`1" && IsOfNet(type.Element) ? type.Arguments[0] : null;

    /// <summary>The type of the elements of a <c>Memory&lt;T&gt;</c> or <c>ReadOnlyMemory&lt;T&gt;</c>.</summary>
    public static CilType? ElementOfMemory(CilType type)
        => type.Kind == CilTypeKind.Generic && type.Element!.Text is "System.Memory`1" or "System.ReadOnlyMemory`1" && IsOfNet(type.Element) ? type.Arguments[0] : null;

    /// <summary>
    /// The types of the keys and of the values when a type is .NET's dictionary, or the interface by which a method is given one to write to. The keys are texts, whole numbers or
    /// <c>bool</c>: to compare others may be code of a project.
    /// </summary>
    public static (CilType Key, CilType Value)? PairOfDictionary(CilType type)
    {
        if (!IsDictionary(type)) return null;
        CilType key = type.Arguments[0];
        if (!key.Is(PrimitiveTypeCode.String))
        {
            CilType number = Underlying(key);
            if (number.Kind != CilTypeKind.Primitive || !(Of(number) is { IsBits: true } || number.Is(PrimitiveTypeCode.Boolean))) throw new NotModeledException($"a dictionary with keys of the type {key.Text}");
        }
        return (key, type.Arguments[1]);
    }

    /// <summary>Whether a type is what <c>foreach</c> asks for the elements of a list.</summary>
    public static bool IsEnumerator(CilType type)
        => type.Kind == CilTypeKind.Generic && type.Element!.Text is Collections + "List`1.Enumerator" or Collections + "IEnumerator`1" && IsOfNet(type.Element);

    /// <summary>
    /// Whether a value of a type is an array in a model. Arrays, lists, spans and dictionaries are, and so many types of the code are one type of the model: that a value has the right one there says nothing.
    /// </summary>
    public static bool IsArrayInModels(CilType type)
        => type.Kind == CilTypeKind.Array || (type.Kind == CilTypeKind.Generic && (IsDictionary(type) || ElementOfList(type) is not null || ElementShown(type) is not null));

    private static bool IsDictionary(CilType type) => type.Kind == CilTypeKind.Generic && type.Element!.Text is Collections + "Dictionary`2" or Collections + "IDictionary`2" && IsOfNet(type.Element);

    public static bool IsOfNet(CilType type, string assembly = "System.Private.CoreLib")
    {
        try
        {
            return type.Assembly!.Resolve(type.Handle).Assembly.Name == assembly;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>
    /// Whether a variable of a type has the place of something that can change. The other types are values, and with them the classes of which all fields are <c>readonly</c> and
    /// have no array and no object that can change: whether two variables have the same object of such a class, only <c>==</c> could tell, and that is refused.
    /// </summary>
    public static bool HasPlace(CilType type) => type.IsReference && !IsFixed(type) && !MethodTranslator.IsExceptionType(type);

    /// <summary>Whether a type is a class of which no object changes once it is made.</summary>
    public static bool IsFixed(CilType type)
    {
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return false;
        try
        {
            return Of(type).Record is { IsFixed: true };
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>Whether a type is a struct or a class of which a value has the fields that the type says, and maybe those of a class derived from it.</summary>
    private static void RequireFields(CodeAssembly assembly, TypeDefinitionHandle handle)
    {
        TypeDefinition type = assembly.Metadata.GetTypeDefinition(handle);
        if ((type.Attributes & TypeAttributes.Interface) != 0 && assembly.Name == "System.Private.CoreLib") throw new NotModeledException("an interface");
        if (IsDelegate(assembly, handle)) throw new NotModeledException("a delegate");
        if (assembly.NameOf(handle) is "System.Object" or "System.ValueType" or "System.Enum" or "System.Delegate" or "System.Array") throw new NotModeledException("an object of an unknown type");
    }

    /// <summary>What <c>this</c> stands for: the fields of the object, or a number for the methods of the number types themselves.</summary>
    public static ModelType OfThis(CilMethod method)
    {
        if (method.On is { } below) return Of(below);
        if (PrimitiveOf(method.Assembly, method.TypeName) is { } code) return Of(method.Assembly.Types.GetPrimitiveType(code));
        if (method.TypeName == "System.Decimal" && method.Assembly.Name == "System.Private.CoreLib") return ModelType.Decimal;
        if (method.TypeName == "System.Numerics.BigInteger" && method.Assembly.Name == "System.Runtime.Numerics") return ModelType.BigInteger;
        if (method.TypeName is "System.Int128" or "System.UInt128" && method.Assembly.Name == "System.Private.CoreLib") return ModelType.Bits128;
        return ModelType.Of(RecordOf(method.Assembly, method.DeclaringType, method.Context.OfType));
    }

    /// <summary>The types that a signature writes in a single byte, by their names.</summary>
    private static readonly FrozenDictionary<string, PrimitiveTypeCode> ShortForms = Enum.GetValues<PrimitiveTypeCode>().ToFrozenDictionary(static c => $"System.{c}");

    private static PrimitiveTypeCode? PrimitiveOf(CodeAssembly assembly, string type)
        => assembly.Name == "System.Private.CoreLib" && ShortForms.TryGetValue(type, out PrimitiveTypeCode code) ? code : null;

    /// <summary>Whether a signature writes a type of .NET in a single byte, as <c>int</c> for <c>System.Int32</c>.</summary>
    /// <param name="from">The assembly with the signature.</param>
    /// <param name="type">What it names there.</param>
    /// <param name="name">The name of that.</param>
    /// <exception cref="NotModeledException">Its library is missing.</exception>
    public static bool HasShortForm(CodeAssembly from, EntityHandle type, string name)
        => ShortForms.ContainsKey(name) && PrimitiveOf(from.Resolve(type).Assembly, name) is not null;

    /// <summary>The type that an instruction names, as a signature would have it. An instruction does not say whether it is a struct, and <c>int</c> is <c>System.Int32</c> there.</summary>
    public static CilType AsInSignature(CilType type)
    {
        if (type.Kind != CilTypeKind.Named) return type;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
        return PrimitiveOf(assembly, assembly.NameOf(handle)) is { } code ? assembly.Types.GetPrimitiveType(code)
            : type with { IsValueType = BaseOf(assembly, assembly.Metadata.GetTypeDefinition(handle)) is "System.ValueType" or "System.Enum" && assembly.NameOf(handle) != "System.Enum" };
    }

    /// <summary>The number type under an enum, else the type itself.</summary>
    public static CilType Underlying(CilType type)
    {
        // An enum inside of a generic type is generic, too.
        CilType declared = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        if (declared.Kind != CilTypeKind.Named || declared.Assembly is not { } from) return type;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = from.Resolve(declared.Handle);
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        if (BaseOf(assembly, definition) != "System.Enum") return type;
        foreach (FieldDefinitionHandle field in definition.GetFields())
        {
            FieldDefinition value = assembly.Metadata.GetFieldDefinition(field);
            if ((value.Attributes & FieldAttributes.Static) == 0) return value.DecodeSignature(assembly.Types, CilContext.None);
        }
        return type;
    }

    public static bool IsStruct(CodeAssembly assembly, TypeDefinitionHandle type)
        // `System.Enum` itself is a class, though what is derived from it is not.
        => BaseOf(assembly, assembly.Metadata.GetTypeDefinition(type)) == "System.ValueType" && !(assembly.Name == "System.Private.CoreLib" && assembly.NameOf(type) == "System.Enum");

    /// <summary>Whether a type is a number, an enum or a struct, so that a variable of it has the value itself.</summary>
    public static bool IsStruct(CilType type)
    {
        if (type.Kind == CilTypeKind.Primitive) return type.Primitive is not (PrimitiveTypeCode.String or PrimitiveTypeCode.Object or PrimitiveTypeCode.Void);
        if (type.Kind == CilTypeKind.Generic) type = type.Element!;
        if (type.Kind != CilTypeKind.Named) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
        return IsStruct(assembly, handle) || BaseOf(assembly, assembly.Metadata.GetTypeDefinition(handle)) == "System.Enum";
    }

    /// <summary>The same for a struct that is no number, in which objects can stand.</summary>
    public static bool IsStructWithFields(CilType type) => type.Kind != CilTypeKind.Primitive && IsStruct(type);

    /// <summary>Whether it is a <c>ref struct</c>, which only stands in variables.</summary>
    public static bool IsRefStruct(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.HasAttributeOfDotnet(assembly.Metadata.GetTypeDefinition(type).GetCustomAttributes(), "System.Runtime.CompilerServices.IsByRefLikeAttribute");

    /// <summary>Whether a class is derived from <c>object</c> and nothing else.</summary>
    public static bool IsPlainClass(CodeAssembly assembly, TypeDefinitionHandle type) => BaseOf(assembly, assembly.Metadata.GetTypeDefinition(type)) == "System.Object";

    public static bool IsDelegate(CodeAssembly assembly, TypeDefinitionHandle type) => BaseOf(assembly, assembly.Metadata.GetTypeDefinition(type)) == "System.MulticastDelegate";

    public static bool IsDelegate(CilType type)
    {
        if (type.Kind == CilTypeKind.Generic) type = type.Element!;
        if (type.Kind != CilTypeKind.Named) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
        return IsDelegate(assembly, handle);
    }

    public static string BaseOf(CodeAssembly assembly, TypeDefinition type)
    {
        if (type.BaseType.IsNil) return "";
        string name = assembly.NameOf(type.BaseType);
        return name is "System.Object" or "System.ValueType" or "System.Enum" or "System.MulticastDelegate" && !assembly.IsOfCoreLib(type.BaseType) ? $"{name} of another library" : name;
    }

    /// <summary>The fields of a struct or class that a model can speak about, and why it is silent about the others.</summary>
    /// <param name="assembly">Where it is defined.</param>
    /// <param name="handle">Which type it is there.</param>
    /// <param name="arguments">What stands for its type parameters.</param>
    public static ModelRecord RecordOf(CodeAssembly assembly, TypeDefinitionHandle handle, IReadOnlyList<CilType> arguments)
    {
        using CodeLibrary.StrictUse strict = assembly.Library.Strict();
        (TypeDefinitionHandle, string) key = (handle, CilContext.KeyOf(arguments));
        if (assembly.Records.TryGetValue(key, out ModelRecord? known)) return known;
        MetadataReader metadata = assembly.Metadata;
        TypeDefinition type = metadata.GetTypeDefinition(handle);
        bool isStruct = IsStruct(assembly, handle);
        if (type.GetGenericParameters().Count != arguments.Count) throw new NotModeledException("a generic type");
        if (IsInterface(assembly, handle) && assembly.Name != "System.Private.CoreLib")
        {
            ModelRecord properties = InterfaceOf(assembly, handle, arguments);
            assembly.Records.Add(key, properties);
            return properties;
        }
        var context = new CilContext(arguments, []);
        // Fields that lie over each other change together.
        bool hasOffsets = (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
        if ((hasOffsets ? !FieldPlaces.AreApart(assembly, handle) : type.GetFields().Count > 0 && type.GetLayout() is { IsDefault: false, Size: > 0 })
            || assembly.HasAttributeOfDotnet(type.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute"))
            throw new NotModeledException("a type with a layout of its own");

        bool isFixed = !isStruct;
        var fields = new List<ModelField>();
        var leftOut = new List<string>();
        var fieldsLeftOut = new List<(FieldDefinitionHandle, CilType?)>();
        var names = new HashSet<string>();
        ModelRecord? below = null;
        if (!isStruct && BaseOf(assembly, type) is not ("System.Object" or ""))
        {
            try
            {
                below = BaseRecordOf(assembly, type, context);
                isFixed &= !below.HasWritableFields;
                leftOut.AddRange(below.LeftOut);
            }
            catch (NotModeledException)
            {
                leftOut.Add($"what it has from {BaseOf(assembly, type)}");
            }
        }
        bool hasWritable = below?.HasWritableFields ?? false;
        foreach (FieldDefinitionHandle field in type.GetFields())
        {
            FieldDefinition definition = metadata.GetFieldDefinition(field);
            if ((definition.Attributes & FieldAttributes.Static) != 0) continue;
            bool isReadOnly = (definition.Attributes & FieldAttributes.InitOnly) != 0 && !assembly.Library.StaticFields.MayBeWritten(assembly, field);
            isFixed &= isReadOnly;
            hasWritable |= !isReadOnly;
            string name = NameOf(metadata.GetString(definition.Name));
            CilType? declared = null;
            try
            {
                declared = definition.DecodeSignature(assembly.Types, context);
                if (ElementOfSpan(declared) is not null) throw new NotModeledException("a span in a field");
                if (HasInterface(declared)) throw new NotModeledException("an interface");
                if (Reaches(declared, assembly, handle, ofInterface: false)) throw new NotModeledException("an object that can lead back here");
                ModelType content = Of(declared);
                // A Memory is never null.
                int mark = content.CanBeNull && ElementOfMemory(declared) is null ? MarkFor(assembly.NullMarkOf(field), definition.DecodeSignature(assembly.Types, CilContext.None)) : 0;
                var made = new ModelField(LeanNames.Own(name), mark == 2 ? ModelType.OptionalOf(content) : content, declared)
                {
                    Handle = field,
                    Home = assembly,
                    IsReadOnly = isReadOnly,
                    IsNeverNull = mark == 1,
                };
                if (!names.Add(made.Name) || ReservedNames.Contains(made.Name)) throw new NotModeledException("a name that is taken");
                fields.Add(made);
            }
            catch (NotModeledException problem)
            {
                leftOut.Add($"{name} ({problem.Construct})");
                if (isStruct) fieldsLeftOut.Add((field, declared));
            }
        }
        string code = assembly.NameOf(handle);
        // A field of the base class keeps its name, unless this class has one with the same name.
        if (below is not null)
        {
            string from = "_of_" + below.Name[(below.Name.LastIndexOf('.') + 1)..];
            fields.InsertRange(0, below.Fields.Select(f => names.Add(f.Name) ? f
                : names.Add(f.Name + from) ? f with { Name = f.Name + from } : throw new NotModeledException("two fields with one name in Lean")));
        }
        var record = new ModelRecord(LeanNames.OfType(assembly, handle, arguments), assembly.CompilerNames.AboutOf(handle) ?? $"`{(isStruct ? "struct" : "class")} {TextOf(code, arguments)}`", fields, leftOut)
        {
            Arguments = arguments,
            Definition = (assembly, handle),
            Base = below,
            HasWritableFields = hasWritable,
            FieldsLeftOut = fieldsLeftOut,
            IsObject = !isStruct,
            // Without a field there would be nothing by which one object differs from another, or from none.
            IsFixed = isFixed && fields.Count > 0 && !fields.Any(static f => f.Type.IsReference || f.Type.HasReferences),
        };
        assembly.Records.Add(key, record);
        return record;
    }

    /// <summary>The fields of the class that a class is derived from.</summary>
    private static ModelRecord BaseRecordOf(CodeAssembly assembly, TypeDefinition type, CilContext context)
    {
        CilType declared = CilMethod.TypeAt(assembly, type.BaseType, context);
        CilType named = declared.Kind == CilTypeKind.Generic ? declared.Element! : declared;
        if (named.Kind != CilTypeKind.Named) throw new NotModeledException("a damaged token");
        (CodeAssembly home, TypeDefinitionHandle handle) = named.Assembly!.Resolve(named.Handle);
        return RecordOf(home, handle, declared.Arguments);
    }

    /// <summary>A type as a person writes it, with <c>&lt;int&gt;</c> in place of the number of its type parameters.</summary>
    public static string TextOf(string name, IReadOnlyList<CilType> arguments)
        => arguments.Count == 0 ? name : $"{WithoutNumbers(name)}<{CilContext.TextOf(arguments)}>";

    /// <summary>The name of a generic type without the number of its type parameters: <c>List`1.Enumerator</c> is <c>List.Enumerator</c>.</summary>
    public static string WithoutNumbers(string name)
    {
        var text = new StringBuilder();
        for (int i = 0; i < name.Length; i++)
        {
            if (name[i] != '`') text.Append(name[i]);
            else while (i + 1 < name.Length && char.IsAsciiDigit(name[i + 1])) i++;
        }
        return text.ToString();
    }

    /// <summary>Whether the fields of a type, and the fields of these, lead to some type. No structure of Lean could have them all.</summary>
    /// <param name="from">Where to begin.</param>
    /// <param name="assembly">Where the other type is defined.</param>
    /// <param name="type">Which type it is there.</param>
    /// <param name="ofInterface">Whether this is about a property of an interface. Only then a model follows the properties of the next one: a class has no field for it.</param>
    private static bool Reaches(CilType from, CodeAssembly assembly, TypeDefinitionHandle type, bool ofInterface)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
        var open = new Stack<(CilType, bool)>([(from, ofInterface)]);
        while (open.TryPop(out (CilType Type, bool OfInterface) last))
        {
            CilType next = last.Type;
            while (next.Kind == CilTypeKind.Array) next = next.Element!;
            CilContext context = new(next.Arguments, []);
            if (next.Kind == CilTypeKind.Generic)
            {
                foreach (CilType argument in next.Arguments) open.Push((argument, last.OfInterface));
                next = next.Element!;
            }
            if (next.Kind != CilTypeKind.Named) continue;
            (CodeAssembly Assembly, TypeDefinitionHandle Handle) definition;
            try
            {
                definition = next.Assembly!.Resolve(next.Handle);
            }
            catch (NotModeledException)
            {
                continue;
            }
            if (definition == (assembly, type)) return true;
            if (IsInterface(definition.Assembly, definition.Handle))
            {
                if (!last.OfInterface || !seen.Add(definition)) continue;
                foreach ((CodeAssembly home, TypeDefinitionHandle asked, IReadOnlyList<CilType> of) in WithAskedFor(definition.Assembly, definition.Handle, context.OfType))
                    foreach ((_, _, CilType gives, _) in PropertiesOf(home, asked, of)) open.Push((gives, true));
                continue;
            }
            if (!seen.Add(definition)) continue;
            MetadataReader metadata = definition.Assembly.Metadata;
            // It has the fields of its base class, too.
            EntityHandle below = metadata.GetTypeDefinition(definition.Handle).BaseType;
            if (!below.IsNil) open.Push((CilMethod.TypeAt(definition.Assembly, below, context), false));
            foreach (FieldDefinitionHandle field in metadata.GetTypeDefinition(definition.Handle).GetFields())
            {
                FieldDefinition declared = metadata.GetFieldDefinition(field);
                if ((declared.Attributes & FieldAttributes.Static) == 0) open.Push((declared.DecodeSignature(definition.Assembly.Types, context), false));
            }
        }
        return false;
    }

    /// <summary>What Lean itself defines for every structure.</summary>
    public static readonly HashSet<string> ReservedNames =
        ["mk", "rec", "recOn", "casesOn", "below", "brecOn", "ind", "noConfusion", "noConfusionType", "ctorIdx", "ctorElim", "ctorElimType", "toCtorIdx"];

    /// <summary>The name of a property for the field that the compiler gives it.</summary>
    public static string NameOf(string field)
    {
        // What a lambda has from the method around it, beside its variables.
        if (field == "<>4__this") return "this_object";
        if (field.StartsWith("CS$<>8__locals", StringComparison.Ordinal)) return "outer_variables";
        if (!field.StartsWith('<') || field.IndexOf('>', StringComparison.Ordinal) is not (> 1 and int end)) return field;
        return field[(end + 1)..] is "k__BackingField" or "P" ? field[1..end] : field;
    }

    /// <summary>The field a token names, wherever it is defined.</summary>
    public static (CodeAssembly Assembly, FieldDefinitionHandle Field) FieldOf(CodeAssembly from, EntityHandle token)
    {
        if (token.Kind == HandleKind.FieldDefinition) return (from, NoConstant(from, (FieldDefinitionHandle)token));
        (CodeAssembly assembly, TypeDefinitionHandle type) = from.Resolve(OwnerOfField(from, token).Handle);
        return (assembly, NoConstant(assembly, FieldNamed(from, token, assembly, type)));
    }

    /// <summary>A constant is in the code that reads it. It has no place, so an instruction that asks for one ends with an exception.</summary>
    private static FieldDefinitionHandle NoConstant(CodeAssembly assembly, FieldDefinitionHandle field)
        => (assembly.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.Literal) == 0 ? field : throw new NotModeledException("a constant that is used as a field");

    /// <summary>The field of an assembly that a token of the same assembly names, or could name. Null when it is one of another assembly, which does not have to be there.</summary>
    public static FieldDefinitionHandle? OwnFieldOf(CodeAssembly assembly, EntityHandle token)
    {
        if (token.Kind == HandleKind.FieldDefinition) return (FieldDefinitionHandle)token;
        using CodeLibrary.StrictUse strict = assembly.Library.Strict();
        CilType owner = OwnerOfField(assembly, token);
        CodeAssembly home;
        TypeDefinitionHandle type;
        try
        {
            (home, type) = assembly.Resolve(owner.Handle);
        }
        catch (NotModeledException)
        {
            // The missing library may say that the type stands here. Whoever asks wants to hear of a field too many and not of one too few.
            return assembly.OwnTypeLike(owner.Handle) is { } own && FieldsNamed(assembly, token, assembly, own).Length > 0 ? FieldNamed(assembly, token, assembly, own) : null;
        }
        return home == assembly ? FieldNamed(assembly, token, assembly, type) : null;
    }

    private static CilType OwnerOfField(CodeAssembly from, EntityHandle token)
    {
        if (token.Kind != HandleKind.MemberReference) throw new NotModeledException("a damaged token");
        CilType owner = CilMethod.TypeAt(from, from.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent, CilContext.None);
        if (owner.Kind == CilTypeKind.Generic) owner = owner.Element!;
        return owner.Kind == CilTypeKind.Named ? owner : throw new NotModeledException("a damaged token");
    }

    private static string FieldNameAt(CodeAssembly from, EntityHandle token) => from.Metadata.GetString(from.Metadata.GetMemberReference((MemberReferenceHandle)token).Name);

    private static FieldDefinitionHandle[] FieldsNamed(CodeAssembly from, EntityHandle token, CodeAssembly assembly, TypeDefinitionHandle type)
    {
        string name = FieldNameAt(from, token);
        return [.. assembly.Metadata.GetTypeDefinition(type).GetFields().Where(f => assembly.Metadata.StringComparer.Equals(assembly.Metadata.GetFieldDefinition(f).Name, name))];
    }

    private static FieldDefinitionHandle FieldNamed(CodeAssembly from, EntityHandle token, CodeAssembly assembly, TypeDefinitionHandle type)
    {
        string name = FieldNameAt(from, token);
        FieldDefinitionHandle[] fields = FieldsNamed(from, token, assembly, type);
        return fields.Length switch
        {
            1 => fields[0],
            0 => throw new NotModeledException($"the missing field {assembly.NameOf(type)}.{name}"),
            // C# has no such type. In CIL the type of the field says which one is meant.
            _ => throw new NotModeledException($"one of several fields with the name {assembly.NameOf(type)}.{name}"),
        };
    }

    /// <summary>The type arguments of the type in which a field or a method stands, as a token names them. None when that type has no type parameters, or the token leaves them open.</summary>
    public static IReadOnlyList<CilType> ArgumentsAround(CodeAssembly from, EntityHandle token)
        => token.Kind == HandleKind.MemberReference ? CilMethod.TypeAt(from, from.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent, CilContext.None).Arguments : [];

    /// <summary>Whether a token in the code of a type names something that stands in this type, with the type parameters as they are. With other type arguments it is another type.</summary>
    public static bool IsOfItself(CodeAssembly from, EntityHandle token, TypeDefinitionHandle type)
        => ArgumentsAround(from, token).Select(static a => a.Text).SequenceEqual(from.Metadata.GetTypeDefinition(type).GetGenericParameters().Select(static (_, n) => $"!{n}"));

    /// <summary>Whether a type in a signature of a class is the class itself, with the type parameters as they are.</summary>
    public static bool IsOfItself(CilType named, CodeAssembly assembly, TypeDefinitionHandle type)
        => (named.Kind == CilTypeKind.Generic ? named.Element : named) is { Kind: CilTypeKind.Named, Assembly: { } home, Handle: var handle } && home == assembly && handle == (EntityHandle)type
            && named.Arguments.Select(static a => a.Text).SequenceEqual(assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Select(static (_, n) => $"!{n}"));

    /// <summary>Whether other code than that of the assembly itself could make a reference to a field, or the assembly does so anywhere.</summary>
    public static bool MayBeReferredTo(CodeAssembly assembly, FieldDefinitionHandle field)
    {
        return !IsHidden(assembly, field) || assembly.ReferredFields.Contains(field);
    }

    /// <summary>Whether only the code of its own assembly can name a field. An attribute can give a method, or a whole library, what is private elsewhere.</summary>
    public static bool IsHidden(CodeAssembly assembly, FieldDefinitionHandle field)
    {
        if (assembly.Library.IsNothingHidden || assembly.Library.ReachesField(assembly, field)) return false;
        FieldAttributes access = assembly.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.FieldAccessMask;
        return access == FieldAttributes.Private || (access is FieldAttributes.Assembly or FieldAttributes.FamANDAssem && !HasFriends(assembly))
            || (assembly.Metadata.GetTypeDefinition(assembly.Metadata.GetFieldDefinition(field).GetDeclaringType()).Attributes & TypeAttributes.VisibilityMask) == TypeAttributes.NestedPrivate;
    }

    /// <summary>
    /// Whether <c>ref</c>, <c>in</c>, <c>out</c>, a span or a memory can lead into an array, an object or a struct: to a field, an element, or a field of an element. What is in another array or object that is kept there is asked for
    /// that one. .NET also gives references to the elements of a list and to the values of a dictionary, and <c>new Span&lt;int&gt;(ref stock.Count)</c> is a span over a field.
    /// </summary>
    /// <param name="types">What is known of the types of the program.</param>
    /// <param name="whole">What is there, and its type in the code. An array or an object has just the elements and fields of its type, unlike a place of which only a reference is known.</param>
    /// <param name="shown">The type of what the reference refers to, or of an element of the span.</param>
    /// <param name="isInArray">Whether what is shown is known to be in an array, as it is with a memory. Then it is in no field that the model leaves out.</param>
    public static bool MayLeadInto(LoadedTypes types, (ModelType Type, CilType Code) whole, (ModelType Type, CilType Code) shown, bool isInArray = false)
    {
        ModelType there = WithoutNull(whole.Type);
        // A key and a value of a dictionary. There is no reference to a key.
        if (PairOfDictionary(whole.Code) is var (_, kept)) return MayLeadTo(types, (there.Element!.Parts[^1].Type, kept), shown, isInArray);
        // And an array of a class can be one of a class that is derived from it.
        if (there.Element is { } element) return MayLeadTo(types, (element, ElementIn(whole.Code)), shown, isInArray) || MayBeOne(WithoutNull(element), WithoutNull(shown.Type));
        // What a property of an interface gives has no place.
        return there.Parts.Any(f => f.Getter is null && f.Home is not null && MayBeReferredTo(f.Home, f.Handle) && MayLeadTo(types, (f.Type, f.Code!), shown, isInArray))
            || (!isInArray && there.Record is { Definition: var (home, _) } record && record.FieldsLeftOut.Any(f => MayBeReferredTo(home, f.Handle) && (f.Code is null || types.MayLieIn(f.Code, shown.Code))));
    }

    /// <summary>
    /// The same for a field or an element: whether it leads to all of it or into it. It does not matter what stands there: a number, a text and an object that never changes are values in a model, but the place where they stand is
    /// given another one. That a place can also have null is a mark of C#, and no other place. <c>MemoryMarshal.AsBytes</c> and <c>MemoryMarshal.Cast</c> show the bytes of numbers as other numbers, so for what has no object in it
    /// the types say nothing.
    /// </summary>
    public static bool MayLeadTo(LoadedTypes types, (ModelType Type, CilType Code) place, (ModelType Type, CilType Code) shown, bool isInArray = false)
    {
        ModelType there = WithoutNull(place.Type);
        return there == WithoutNull(shown.Type) || (types.MayBeNumbers(place.Code) && types.MayBeNumbers(shown.Code)) || (!there.CanBeNull && MayLeadInto(types, place, shown, isInArray));
    }

    /// <summary>The type of the elements of an array, a list, a span or a memory.</summary>
    public static CilType ElementIn(CilType type) => ElementOfList(type) ?? ElementShown(type) ?? type.Element!;

    /// <summary>What a span or a memory shows. Null for all other types.</summary>
    public static CilType? ElementShown(CilType type) => ElementOfSpan(type) ?? ElementOfMemory(type);

    private static ModelType WithoutNull(ModelType type) => type.IsOptional ? WithoutNull(type.Element!) : type;

    /// <summary>
    /// Whether two references can be to the same thing. An array of <c>int</c> can also be taken as one of <c>uint</c>, and an object as one of the class it is derived from, or as one behind an interface.
    /// </summary>
    public static bool MayBeOne(ModelType a, ModelType b)
    {
        if (a == b) return true;
        if (a.Element is { } inFirst && b.Element is { } inSecond) return MayBeOne(inFirst, inSecond);
        return a.Record is { IsObject: true, Definition: { } first } one && b.Record is { IsObject: true, Definition: { } second } other
            && (one.IsInterface ? other.IsInterface || MayImplement(second, first) : other.IsInterface ? MayImplement(first, second) : Derives(first, second) || Derives(second, first));

        // A class that is not sealed can have one derived from it that has any interface.
        static bool MayImplement((CodeAssembly Assembly, TypeDefinitionHandle Type) from, (CodeAssembly, TypeDefinitionHandle) wanted)
        {
            if ((from.Assembly.Metadata.GetTypeDefinition(from.Type).Attributes & TypeAttributes.Sealed) == 0) return true;
            var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
            var open = new Stack<(CodeAssembly Assembly, TypeDefinitionHandle Type)>([from]);
            while (open.TryPop(out (CodeAssembly Assembly, TypeDefinitionHandle Type) next))
            {
                if (next == wanted) return true;
                if (!seen.Add(next)) continue;
                TypeDefinition type = next.Assembly.Metadata.GetTypeDefinition(next.Type);
                foreach (EntityHandle above in type.GetInterfaceImplementations().Select(i => next.Assembly.Metadata.GetInterfaceImplementation(i).Interface).Append(type.BaseType))
                    if (!above.IsNil) open.Push(DefinitionOf(next.Assembly, above));
            }
            return false;
        }

        static bool Derives((CodeAssembly Assembly, TypeDefinitionHandle Type) from, (CodeAssembly, TypeDefinitionHandle) wanted)
        {
            while (true)
            {
                EntityHandle of = from.Assembly.Metadata.GetTypeDefinition(from.Type).BaseType;
                if (of.IsNil) return false;
                from = DefinitionOf(from.Assembly, of);
                if (from == wanted) return true;
            }
        }

        // What stands for the type parameters is not looked at: with others it is another type, but that is rare and only asks for a condition too many.
        static (CodeAssembly Assembly, TypeDefinitionHandle Type) DefinitionOf(CodeAssembly assembly, EntityHandle type)
        {
            if (type.Kind == HandleKind.TypeSpecification)
            {
                BlobReader signature = assembly.Metadata.GetBlobReader(assembly.Metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
                // A generic type, whether it is a class or a struct, and its name.
                if (signature.ReadSignatureTypeCode() != SignatureTypeCode.GenericTypeInstance) throw new NotModeledException("a base class that is no class");
                signature.ReadCompressedInteger();
                type = signature.ReadTypeHandle();
            }
            return assembly.Resolve(type);
        }
    }

    /// <summary>
    /// Whether two types say that nothing is of both, although a model has one type for them. An array is no list, and a list of one type is none of another. So it is with dictionaries, also
    /// with the interface of one, since what is given for it is taken to be .NET's own. Another interface says nothing.
    /// </summary>
    public static bool AreApart(CilType a, CilType b)
    {
        bool isListA = IsList(a), isListB = IsList(b);
        if (isListA && isListB) return !a.SameAs(b);
        if (a.Kind == CilTypeKind.Array && b.Kind == CilTypeKind.Array) return AreApart(a.Element!, b.Element!);
        if (PairOfDictionary(a) is var (key, value)) return PairOfDictionary(b) is var (otherKey, otherValue) ? !key.SameAs(otherKey) || !value.SameAs(otherValue) : isListB || b.Kind == CilTypeKind.Array;
        if (PairOfDictionary(b) is not null) return isListA || a.Kind == CilTypeKind.Array;
        return (isListA && b.Kind == CilTypeKind.Array) || (isListB && a.Kind == CilTypeKind.Array);

        static bool IsList(CilType type) => type.Kind == CilTypeKind.Generic && type.Element!.Text == Collections + "List`1" && IsOfNet(type.Element);
    }

    /// <summary>Whether code of another assembly can have a class that is below a type.</summary>
    /// <param name="type">The type.</param>
    /// <param name="isNetOne">Whether all of .NET counts as one assembly. Its assemblies are friends of each other.</param>
    public static bool IsForOthers(CilType type, bool isNetOne = true)
    {
        if (type.Kind == CilTypeKind.AnyClass || type.Is(PrimitiveTypeCode.Object)) return true;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return false;
        // Any method can be given to a delegate.
        if (IsDelegate(type)) return true;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!);
        MetadataReader metadata = assembly.Metadata;
        bool forFriends = !(isNetOne && assembly.IsPartOfDotnet) && HasFriends(assembly);
        for (TypeDefinition around = metadata.GetTypeDefinition(handle); ; around = metadata.GetTypeDefinition(around.GetDeclaringType()))
        {
            TypeAttributes visible = around.Attributes & TypeAttributes.VisibilityMask;
            if (!(visible is TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NestedFamily or TypeAttributes.NestedFamORAssem || (forFriends && visible is not TypeAttributes.NestedPrivate))) return false;
            if (around.GetDeclaringType().IsNil) break;
        }
        // Who cannot call a constructor cannot derive from a class, and nobody can from one that is sealed.
        TypeDefinition definition = metadata.GetTypeDefinition(handle);
        return (definition.Attributes & TypeAttributes.Sealed) == 0 && ((definition.Attributes & TypeAttributes.Interface) != 0 || definition.GetMethods().Select(metadata.GetMethodDefinition).Any(m => metadata.GetString(m.Name) == ".ctor"
            && (m.Attributes & MethodAttributes.MemberAccessMask) is var access && (access is MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamORAssem || (forFriends && access is not (MethodAttributes.Private or MethodAttributes.PrivateScope)))));
    }

    /// <summary>Whether an object of a class that a caller has written can stand behind a type. From some types only the compiler derives, and the classes that it makes have no methods of their own for what these have.</summary>
    public static bool IsOfCallers(CilType type) => IsForOthers(type) && type is not { Kind: CilTypeKind.Named, Text: "System.Delegate" or "System.MulticastDelegate" or "System.Array" };

    public static bool HasFriends(CodeAssembly assembly)
        => assembly.HasAttributeOfDotnet(assembly.Metadata.GetAssemblyDefinition().GetCustomAttributes(), "System.Runtime.CompilerServices.InternalsVisibleToAttribute");
}
