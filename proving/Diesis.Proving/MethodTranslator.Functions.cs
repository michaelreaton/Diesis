// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <remarks>
/// A delegate is known by the method that it runs and by the object it runs it on, and has no place in a model. A method that is given one has a model of its own for
/// each: that of a call with <c>x => x + 1</c> is another one than that of a call with <c>x => x * 2</c>. So a delegate that comes from outside, or out of a field, is refused.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Where delegates of lambdas are made for whose object <see cref="ForgetKeptDelegates"/> has put null.</summary>
    private readonly HashSet<int> _forObjectLeftOut = [];

    /// <summary>
    /// The compiler makes a delegate without captured variables once, and keeps it in a hidden field: <c>field ?? (field = new Func(…))</c>. What is left here is to make it. That is right when both ways give a delegate
    /// with the same method, which <see cref="KeptDelegates"/> finds out, and when the first use of the class with the field cannot fail.
    /// </summary>
    private void ForgetKeptDelegates(MethodBodyBlock body, List<CilInstruction> code)
    {
        HashSet<int>? targets = null;
        for (int i = 0; i + 8 < code.Count; i++)
        {
            if (code[i].Operation != ILOpCode.Ldsfld || !KeptDelegates.IsAskedAt(code, i, targets ??= KeptDelegates.TargetsIn(body, code))) continue;
            if (FieldOf(code[i]) is not { } kept || kept.Assembly != _assembly || !_assembly.KeptDelegates.Contains(kept.Field) || !LambdaClass.CannotFail(_assembly, _assembly.Metadata.GetFieldDefinition(kept.Field).GetDeclaringType())) continue;
            // The object of a lambda that captures nothing has no fields. Without an object .NET refuses to make the delegate.
            if (code[i + 4].Operation == ILOpCode.Ldsfld && !(Resolve(code[i + 5]) is { HasNoObject: true } lambda && FieldOf(code[i + 4]) is { } holder && holder == (lambda.Assembly, LambdaClass.ObjectIn(lambda.Assembly, lambda.DeclaringType)))) continue;
            if (code[i + 4].Operation == ILOpCode.Ldsfld) _forObjectLeftOut.Add(code[i + 6].Offset);
            foreach (int k in (int[])[0, 1, 2, 3, 7, 8]) code[i + k] = code[i + k] with { Operation = ILOpCode.Nop, Operand = 0 };
            code[i + 4] = code[i + 4] with { Operation = ILOpCode.Ldnull, Operand = 0 };
        }

        (CodeAssembly Assembly, FieldDefinitionHandle Field)? FieldOf(CilInstruction instruction)
        {
            try
            {
                return CodeTypes.FieldOf(_assembly, Token(instruction));
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }

    private static bool IsFunction(ModelValue value) => value.Type.Kind == ModelTypeKind.Function;

    /// <summary>The object that a delegate runs its method on, or null when there is none.</summary>
    private static ModelValue? ObjectOf(ModelValue function) => function.Arguments.Count == 0 ? null : function.Arguments[0];

    /// <summary>The same delegate with another object.</summary>
    private ModelValue On(ModelValue function, ModelValue? value) => _values.Function(function.Type, function.Function!, value);

    /// <summary>Whether a constructor makes the object for the variables that a lambda shares with the method around it, and does nothing more.</summary>
    private static bool IsForVariables(CilMethod constructor)
    {
        if (!constructor.Assembly.IsMadeByCompiler(constructor.DeclaringType) || CodeTypes.IsStruct(constructor.Assembly, constructor.DeclaringType) || constructor.Signature.ParameterTypes.Length > 0 || constructor.Address == 0 || MayRunStaticConstructor(constructor)) return false;
        CilInstruction[] code = constructor.CodeToFollow();
        return code is [{ Operation: ILOpCode.Ldarg_0 }, { Operation: ILOpCode.Call }, { Operation: ILOpCode.Ret }]
            && CilMethod.Resolve(constructor.Assembly, CilStack.TokenOf(code[1]), constructor.Context) is { TypeName: "System.Object", IsConstructor: true, Assembly.Name: "System.Private.CoreLib" };
    }

    /// <summary>The method that a call runs when some of its arguments are delegates: for each choice of them it is another one. In place of a delegate, it is given the object of it.</summary>
    /// <param name="callee">The method that is called.</param>
    /// <param name="given">The arguments. Those that are delegates become their objects.</param>
    /// <param name="instruction">The call.</param>
    private CilMethod WithFunctions(CilMethod callee, ModelValue?[] given, CilInstruction instruction)
    {
        IReadOnlyList<CodeParameter> parameters = callee.Parameters;
        int before = callee.IsStatic ? 0 : 1;
        var functions = new List<CodeFunction>();
        for (int i = before; i < given.Length; i++)
        {
            if (given[i] is not { Function: { } method } function || !IsFunction(function)) continue;
            int? same = null;
            if (ObjectOf(function) is { Place: { } on })
            {
                for (int j = 0; j < given.Length && same is null; j++)
                {
                    if (given[j] is not { } other || !parameters[j].IsPlace) continue;
                    // The object that is being made is one that nobody has.
                    if (parameters[j] is { IsThis: true, IsOnlyWritten: true } && other.Place is { } made && on.IsIn(made)) throw Refuse("a delegate for an object that is not ready", instruction);
                    // An earlier delegate, or an argument that is the object itself.
                    if (IsFunction(other) ? j < i && ObjectOf(other) == ObjectOf(function) : other == ObjectOf(function)) same = j;
                }
            }
            functions.Add(new CodeFunction(i - before, method, same));
        }
        foreach (CodeFunction function in functions)
        {
            ref ModelValue? argument = ref given[function.Parameter + before];
            argument = function.Same is null ? ObjectOf(argument!) ?? _unknown.OfAnyLength() : _unknown.OfAnyLength();
        }
        return new CilMethod(callee.Assembly, callee.Handle, callee.Context, functions);
    }

    private bool NewDelegate(CilMethod constructor, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        ModelValue pointer = Pop(state, instruction);
        ModelValue target = Pop(state, instruction);
        if (pointer.Function is not { } method || pointer.Type != ModelType.Opaque) throw Refuse("a delegate that is not made from a method", instruction);
        CilMethod called = CilMethod.OfType(constructor.Assembly, constructor.DeclaringType).FirstOrDefault(static m => m.Name == "Invoke") ?? throw Refuse("a delegate", instruction);
        called = new CilMethod(called.Assembly, called.Handle, constructor.Context);
        // A delegate may give back a string where its method says object. Then the two would not name one type.
        if (!called.Signature.ReturnType.SameAs(method.Signature.ReturnType) || !CilContext.AreSame(called.Signature.ParameterTypes, method.Signature.ParameterTypes))
            throw Refuse("a delegate with other types than its method", instruction);
        if (method.IsStatic || method.HasNoObject)
        {
            if (target != _null) throw Refuse("a delegate that brings its first argument along", instruction);
            if (!method.IsStatic && !_forObjectLeftOut.Contains(OriginOf(instruction.Offset))) throw RefuseNoObject();
            Push(state, _values.Function(ModelType.Function, method, null));
            return true;
        }
        if (target == _null || CodeTypes.IsStruct(method.Assembly, method.DeclaringType)) throw RefuseNoObject();
        // A text may be null, and .NET refuses to make a delegate that would call a method of it.
        if (IsCharacters(target) && !Fails(_values.IsNull(target), "System.ArgumentException", ref place)) return false;
        if (target.Place is { } from)
        {
            if (from.Path.Any(static s => s.Index is not null)) throw Refuse("a delegate for an object in an array", instruction);
            if (Read(state, target, instruction).Type.Record is { IsFixed: true }) target = Settle(state, target, instruction);
        }
        else
        {
            FollowValue(target, instruction);
        }
        Push(state, _values.Function(ModelType.Function, method, target));
        return true;

        NotModeledException RefuseNoObject() => Refuse("a delegate for a method of a struct or of no object", instruction);
    }

    /// <summary>A call of a delegate is a call of its method. Null when it is a call of anything else.</summary>
    private bool? CallOfDelegate(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.Name != "Invoke" || callee.IsStatic || !CodeTypes.IsDelegate(callee.Assembly, callee.DeclaringType)) return null;
        int count = callee.Signature.ParameterTypes.Length;
        if (state.Stack.Count <= count) throw Refuse("an empty stack", instruction);
        int at = state.Stack.Count - count - 1;
        if (state.Stack[at] is not { Function: { } method } function || !IsFunction(function)) throw Refuse("a delegate that is not known", instruction);
        if (place is null) return false;
        // That it is the one of the delegate's type was looked at when the delegate was made.
        if (method.IsStatic)
        {
            state.Stack.RemoveAt(at);
            // What these give back is a part of the array that they are given.
            if ((CallOfMemoryTrim(method, [.. method.Signature.ParameterTypes], method.Signature.ReturnType, instruction, state, ref place) ?? CallOfPath(method, instruction, state, ref place)) is { } part) return part;
        }
        else
        {
            state.Stack[at] = ObjectOf(function) ?? _unknown.OfAnyLength();
            // The models of these are given the characters of the text.
            if (ChangedTextModel(method) is not null && CallOfText(method, instruction, state, ref place) is { } changed) return changed;
        }
        return Call(method, false, instruction, state, ref place, isInstead: true);
    }
}

/// <summary>
/// Names for what the compiler has made of a lambda, of a local function and of the variables that they share with the method around them. Its own names count all methods of the type,
/// and would be others as soon as somebody writes one more method above. A proof should not notice that.
/// </summary>
internal sealed class CompilerNames
{
    private readonly Dictionary<MethodDefinitionHandle, string> _methods = [];
    private readonly Dictionary<TypeDefinitionHandle, string> _types = [];
    private readonly Dictionary<EntityHandle, string> _about = [];
    private readonly CodeAssembly _assembly;

    public CompilerNames(CodeAssembly assembly)
    {
        _assembly = assembly;
        try
        {
            Read(assembly);
        }
        catch (System.BadImageFormatException)
        {
            // Where a file is damaged, the names stay as they are. What needs the damaged place is refused when it is read.
        }
    }

    private void Read(CodeAssembly assembly)
    {
        MetadataReader metadata = assembly.Metadata;
        var methods = new List<(MethodDefinitionHandle Handle, string Name, string Exact)>();
        // Which method a number of the compiler stands for, within one type.
        var numbered = new Dictionary<(TypeDefinitionHandle Owner, string Number), string>();
        foreach (MethodDefinitionHandle handle in metadata.MethodDefinitions)
        {
            MethodDefinition method = metadata.GetMethodDefinition(handle);
            string name = metadata.GetString(method.Name);
            int end = name.IndexOf(">b__", System.StringComparison.Ordinal);
            bool isLambda = end > 0;
            if (!isLambda) end = name.IndexOf(">g__", System.StringComparison.Ordinal);
            if (end <= 0 || name[0] != '<') continue;
            string around = name[1..end] switch { ".ctor" => "new", ".cctor" => "static", var other => other.Replace('.', '_') };
            string rest = name[(end + 4)..];
            TypeDefinitionHandle type = method.GetDeclaringType();
            TypeDefinitionHandle owner = OwnerOf(type);
            string own = isLambda ? rest : rest[(rest.IndexOf('|', System.StringComparison.Ordinal) + 1)..];
            // A lambda with captured variables stands in a class that has the number of the method.
            string number = own.Contains('_', System.StringComparison.Ordinal) ? own[..own.IndexOf('_', System.StringComparison.Ordinal)] : NumberOf(type) is { } parts ? parts.Method : own;
            string last = own[(own.LastIndexOf('_') + 1)..];
            string shown = isLambda ? $"{around}_lambda{Next(last)}" : $"{around}_{rest[..System.Math.Max(rest.IndexOf('|', System.StringComparison.Ordinal), 0)]}";
            methods.Add((handle, $"{MetadataTokens.GetToken(owner)}.{shown}", $"{shown}_{number}_{last}"));
            _about[handle] = isLambda ? $"lambda {Next(last)} in `{assembly.NameOf(owner)}.{around}`" : $"the local function `{shown[(around.Length + 1)..]}` in `{assembly.NameOf(owner)}.{around}`";
            numbered[(owner, number)] = around;
        }
        foreach (IGrouping<string, (MethodDefinitionHandle Handle, string Name, string Exact)> one in methods.GroupBy(static m => m.Name))
            foreach ((MethodDefinitionHandle handle, string name, string exact) in one) _methods.Add(handle, one.Count() == 1 ? name[(name.IndexOf('.', System.StringComparison.Ordinal) + 1)..] : exact);

        var types = new List<(TypeDefinitionHandle Handle, string Name, string Exact)>();
        foreach (TypeDefinitionHandle handle in metadata.TypeDefinitions)
        {
            TypeDefinitionHandle owner = OwnerOf(handle);
            if (NumberOf(handle) is not var (method, scope) || !numbered.TryGetValue((owner, method), out string? around)) continue;
            string shown = $"{around}_variables{(scope == "0" ? "" : Next(scope))}";
            _about[handle] = $"variables that a lambda or a local function shares with `{assembly.NameOf(owner)}.{around}`";
            types.Add((handle, $"{MetadataTokens.GetToken(owner)}.{shown}", $"{shown}_{method}_{scope}"));
        }
        foreach (IGrouping<string, (TypeDefinitionHandle Handle, string Name, string Exact)> one in types.GroupBy(static t => t.Name))
            foreach ((TypeDefinitionHandle handle, string name, string exact) in one)
                _types.Add(handle, $"{assembly.NameOf(OwnerOf(handle))}.{(one.Count() == 1 ? name[(name.IndexOf('.', System.StringComparison.Ordinal) + 1)..] : exact)}");
    }

    /// <summary>The type that a person has written around one of the compiler.</summary>
    public TypeDefinitionHandle OwnerOf(TypeDefinitionHandle type)
    {
        // In a damaged file they could stand in a circle.
        for (int i = 0; i < 100 && _assembly.Metadata.GetString(_assembly.Metadata.GetTypeDefinition(type).Name).StartsWith('<') && _assembly.Metadata.GetTypeDefinition(type).GetDeclaringType() is { IsNil: false } outer; i++) type = outer;
        return type;
    }

    /// <summary>The name of a lambda or a local function, without its type. Null for any other method.</summary>
    public string? Of(MethodDefinitionHandle method) => _methods.GetValueOrDefault(method);

    /// <summary>The full name of the type for the variables that a lambda or a local function shares. Null for any other type.</summary>
    public string? Of(TypeDefinitionHandle type) => _types.GetValueOrDefault(type);

    /// <summary>What a method or a type of the compiler is, for a reader. Null for any other.</summary>
    public string? AboutOf(EntityHandle handle) => _about.GetValueOrDefault(handle);

    /// <summary>The compiler counts from zero.</summary>
    private static string Next(string number) => int.TryParse(number, System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out int value) ? (value + 1L).ToString(System.Globalization.CultureInfo.InvariantCulture) : number;

    /// <summary>The number of the method and that of the block in it, of a type for captured variables.</summary>
    private (string Method, string Scope)? NumberOf(TypeDefinitionHandle type)
    {
        const string begin = "<>c__DisplayClass";
        string name = _assembly.Metadata.GetString(_assembly.Metadata.GetTypeDefinition(type).Name);
        if (!name.StartsWith(begin, System.StringComparison.Ordinal)) return null;
        string[] numbers = CodeTypes.WithoutNumbers(name)[begin.Length..].Split('_');
        return numbers.Length == 2 ? (numbers[0], numbers[1]) : null;
    }
}
