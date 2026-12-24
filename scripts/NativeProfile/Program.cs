// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

// NativeProfile OUT.mibc RSP RUN [RUN ...]: a static profile for the native compiler from instrumented runs of
// the managed build. scripts/arena-profile.sh makes the runs and calls this. Never linked into the checker.
//
// RSP is the response file of a native build; it names the assemblies the methods are looked up in.
// RUN.txt holds the edge counts the runtime writes (DOTNET_WritePGOData), RUN.jit the order in which the jit compiled
// the methods, with their type arguments (DOTNET_JitDisasmSummary); the text lists the same methods from last to first.
// The profile is an assembly whose code names each method and its counts (dotnet/runtime, MibcEmitter.cs).
using System; using System.Collections.Generic; using System.Collections.Immutable; using System.IO; using System.IO.Compression; using System.Linq;
using System.Reflection; using System.Reflection.Metadata; using System.Reflection.Metadata.Ecma335; using System.Reflection.PortableExecutable;
using System.Text.RegularExpressions;

var runs = args[2..];
var world = new World(File.ReadLines(args[1]).Select(l => l.StartsWith("-r:") ? l[3..] : l).Where(l => l.EndsWith(".dll") && File.Exists(l)));
var counts = new Dictionary<string, (Method M, List<(int At, int To, long N)> Edges)>();
int used = 0, skipped = 0;
foreach (string run in runs)
{
    var jitted = File.ReadLines(run + ".jit").Where(l => l.Contains("Instrumented Tier0")).Select(Method.Parse).Reverse().ToList();
    // Only methods of one name and size can be mistaken for each other: those that differ in their type arguments.
    var waiting = jitted.GroupBy(m => (m.Plain, m.Size)).ToDictionary(g => g.Key, g => new Queue<Method>(g));
    foreach (var r in Records(run + ".txt"))
    {
        if (!waiting.TryGetValue((r.Name, r.Size), out var queue) || !queue.TryDequeue(out var m)) { skipped++; if (r.Name.StartsWith("Diesis")) Console.WriteLine($"no compilation found: {r.Name}"); continue; }
        if (!counts.TryGetValue(m.Text, out var had)) { counts.Add(m.Text, (m, r.Edges)); used++; }
        else if (had.Edges.Count == r.Edges.Count && had.Edges.Zip(r.Edges).All(p => p.First.At == p.Second.At && p.First.To == p.Second.To))
            counts[m.Text] = (m, had.Edges.Zip(r.Edges, (a, b) => (a.At, a.To, a.N + b.N)).ToList());
    }
}
// Methods left out on purpose. The first five got slower with their counts than without: too much is inlined into them,
// and values move to memory (1% on 100,000 declarations). The others call themselves on deep terms; their counts are worth
// nothing and make their stack frames two to ten times as large. A name that no longer exists does no harm.
var better = new Regex(@":(InferAppFrom|Fill|CompilePlanNode|IsDefEqLam|EvaluateDomain"
    + @"|EvalApp2|EvalAppMulti|EvalRevAppMulti|ApplyRuleShape|InferRemaining|InferAppLarge)\b");
var emit = new Emitter(world);
foreach (var (m, edges) in counts.Values.OrderBy(v => v.M.Text, StringComparer.Ordinal)) if (edges.Count > 0 && !better.IsMatch(m.Text)) emit.Add(m, edges);
emit.Write(args[0]);
Console.WriteLine($"{emit.Done} methods written, {emit.Lost.Count} not found in the assemblies, {skipped} records without a compilation, {used} read, {new FileInfo(args[0]).Length} bytes");
foreach (string l in emit.Lost.Where(l => l.Contains("Diesis")).Take(20)) Console.WriteLine("  lost: " + l);

static IEnumerable<(string Name, int Size, List<(int At, int To, long N)> Edges)> Records(string path)
{
    string name = ""; int size = 0; var edges = new List<(int At, int To, long N)>(); bool open = false; (int At, int To)? edge = null;
    foreach (string l in File.ReadLines(path))
    {
        if (l.StartsWith("@@@"))
        {
            if (open) yield return (name, size, edges);
            size = Convert.ToInt32(Regex.Match(l, "ilSize 0x([0-9A-F]+)").Groups[1].Value, 16); edges = new(); open = true; edge = null;
        }
        else if (l.StartsWith("MethodName: ")) name = l[12..].Trim();
        else if (l.StartsWith("Schema "))
        {
            var p = l.Split(' '); edge = int.Parse(p[2]) is 0x181 or 0x182 ? (int.Parse(p[4]), int.Parse(p[8])) : null;
        }
        else if (edge is { } e && l.Length > 0 && char.IsDigit(l[0]))
        {
            var p = l.Split(' ', StringSplitOptions.RemoveEmptyEntries); edges.Add((e.At, e.To, uint.Parse(p[0]) | (p.Length > 1 ? (long)uint.Parse(p[1]) << 32 : 0))); edge = null;
        }
    }
    if (open) yield return (name, size, edges);
}

/// A type as the jit prints it: Name`n[args], with [] or [,] for arrays.
sealed record Shape(string Name, Shape[] Args, int Rank = 0)
{
    public static Shape Read(string s, ref int i)
    {
        int from = i; while (i < s.Length && s[i] is not ('[' or ']' or ',')) i++;
        var t = new Shape(s[from..i], []);
        while (i < s.Length && s[i] == '[')
        {
            if (s[i + 1] is ']' or ',') { int k = 1; i++; while (s[i] == ',') { k++; i++; } i++; t = new Shape("", [t], k); }
            else { t = t with { Args = List(s, ref i) }; }
        }
        return t;
    }
    public static Shape[] List(string s, ref int i)
    {
        var all = new List<Shape>(); do { i++; all.Add(Read(s, ref i)); } while (s[i] == ','); i++; return all.ToArray();
    }
}

sealed record Method(string Text, string Plain, Shape Owner, string Name, Shape[] Args, string[] Parameters, int Size)
{
    public static Method Parse(string line)
    {
        string s = Regex.Replace(line, @"^\s*\d+: JIT compiled ", ""); int cut = s.LastIndexOf(" [Instrumented"); int size = int.Parse(Regex.Match(s[cut..], @"IL size=(\d+)").Groups[1].Value);
        s = s[..cut]; int colon = 0, deep = 0;
        for (; colon < s.Length; colon++) { if (s[colon] == '[') deep++; else if (s[colon] == ']') deep--; else if (s[colon] == ':' && deep == 0) break; }
        int i = 0; var owner = Shape.Read(s[..colon], ref i); string rest = s[(colon + 1)..];
        int p = rest.IndexOf('('); string head = p < 0 ? rest : rest[..p]; int b = head.IndexOf('['); Shape[] margs = [];
        if (b > 0) { int k = b; margs = Shape.List(head, ref k); head = head[..b]; }
        var pars = new List<string>(); if (p >= 0) { int d = 0, f = p + 1; for (int k = p + 1; k < rest.Length; k++) { char c = rest[k]; if (c == '[') d++; else if (c == ']') d--; else if (d == 0 && c is ',' or ')') { if (k > f) pars.Add(rest[f..k]); f = k + 1; if (c == ')') break; } } }
        return new(s, s[..colon] + "." + head, owner, head, margs, pars.ToArray(), size);
    }
}

sealed class World
{
    public readonly Dictionary<string, (MetadataReader R, PEReader P, TypeDefinitionHandle H)> Types = new();
    public World(IEnumerable<string> paths)
    {
        foreach (string p in paths)
        {
            var pe = new PEReader(new MemoryStream(File.ReadAllBytes(p))); if (!pe.HasMetadata) continue; var r = pe.GetMetadataReader();
            foreach (var h in r.TypeDefinitions) Types.TryAdd(Full(r, h), (r, pe, h));
        }
    }
    public static string Full(MetadataReader r, TypeDefinitionHandle h)
    {
        var t = r.GetTypeDefinition(h); string n = r.GetString(t.Name);
        if (!t.GetDeclaringType().IsNil) return Full(r, t.GetDeclaringType()) + "+" + n;
        string s = r.GetString(t.Namespace); return s.Length == 0 ? n : s + "." + n;
    }
}

sealed class Emitter(World world) : ISignatureTypeProvider<Action<SignatureTypeEncoder>, MetadataReader>
{
    readonly MetadataBuilder _m = new(); readonly BlobBuilder _il = new(); readonly Dictionary<string, AssemblyReferenceHandle> _assemblies = new();
    readonly Dictionary<string, EntityHandle> _types = new(); readonly SortedDictionary<string, (BlobBuilder Code, InstructionEncoder Il)> _groups = new(StringComparer.Ordinal);
    public int Done; public readonly List<string> Lost = new();

    static readonly Dictionary<string, PrimitiveTypeCode> Basic = new()
    {
        ["bool"] = PrimitiveTypeCode.Boolean, ["byte"] = PrimitiveTypeCode.SByte, ["ubyte"] = PrimitiveTypeCode.Byte, ["short"] = PrimitiveTypeCode.Int16, ["ushort"] = PrimitiveTypeCode.UInt16,
        ["char"] = PrimitiveTypeCode.Char, ["int"] = PrimitiveTypeCode.Int32, ["uint"] = PrimitiveTypeCode.UInt32, ["long"] = PrimitiveTypeCode.Int64, ["ulong"] = PrimitiveTypeCode.UInt64,
        ["float"] = PrimitiveTypeCode.Single, ["double"] = PrimitiveTypeCode.Double, ["nint"] = PrimitiveTypeCode.IntPtr, ["nuint"] = PrimitiveTypeCode.UIntPtr,
    };

    AssemblyReferenceHandle Assembly(string name)
    {
        if (!_assemblies.TryGetValue(name, out var h)) _assemblies[name] = h = _m.AddAssemblyReference(_m.GetOrAddString(name), new Version(0, 0, 0, 0), default, default, default, default);
        return h;
    }
    EntityHandle Ref(MetadataReader r, TypeDefinitionHandle h)
    {
        string full = World.Full(r, h); if (_types.TryGetValue(full, out var got)) return got; var t = r.GetTypeDefinition(h);
        EntityHandle scope = t.GetDeclaringType().IsNil ? Assembly(r.GetString(r.GetAssemblyDefinition().Name)) : Ref(r, t.GetDeclaringType());
        return _types[full] = _m.AddTypeReference(scope, _m.GetOrAddString(r.GetString(t.Namespace)), _m.GetOrAddString(r.GetString(t.Name)));
    }
    EntityHandle Named(string full)
    {
        if (full == "System.__Canon") return _types.TryGetValue(full, out var c) ? c : _types[full] = _m.AddTypeReference(Assembly("System.Private.Canon"), _m.GetOrAddString("System"), _m.GetOrAddString("__Canon"));
        return world.Types.TryGetValue(full, out var t) ? Ref(t.R, t.H) : throw new KeyNotFoundException(full);
    }
    bool IsValue(string full)
    {
        if (full == "System.__Canon") return false; var (r, _, h) = world.Types[full]; var b = r.GetTypeDefinition(h).BaseType; if (b.IsNil) return false;
        string n = b.Kind == HandleKind.TypeReference ? r.GetString(r.GetTypeReference((TypeReferenceHandle)b).Name) : b.Kind == HandleKind.TypeDefinition ? r.GetString(r.GetTypeDefinition((TypeDefinitionHandle)b).Name) : "";
        return (n is "ValueType" or "Enum") && full != "System.Enum";
    }
    void Encode(Shape s, SignatureTypeEncoder e)
    {
        if (s.Rank == 1) { Encode(s.Args[0], e.SZArray()); return; }
        if (s.Rank > 1) throw new KeyNotFoundException("array");
        if (Basic.TryGetValue(s.Name, out var p)) { e.PrimitiveType(p); return; }
        if (s.Args.Length == 0) { e.Type(Named(s.Name), IsValue(s.Name)); return; }
        var g = e.GenericInstantiation(Named(s.Name), s.Args.Length, IsValue(s.Name)); foreach (var a in s.Args) Encode(a, g.AddArgument());
    }

    public void Add(Method m, List<(int At, int To, long N)> edges)
    {
        try
        {
            if (!world.Types.TryGetValue(m.Owner.Name, out var t)) throw new KeyNotFoundException(m.Owner.Name);
            var same = t.R.GetTypeDefinition(t.H).GetMethods().Where(h => { var d = t.R.GetMethodDefinition(h); return d.RelativeVirtualAddress != 0 && t.R.GetString(d.Name) == m.Name
                && d.GetGenericParameters().Count == m.Args.Length && t.P.GetMethodBody(d.RelativeVirtualAddress).GetILReader().Length == m.Size; }).ToList();
            if (same.Count > 1) same = same.Where(h => t.R.GetMethodDefinition(h).DecodeSignature(new Counter(), 0).ParameterTypes.Length == m.Parameters.Length).ToList();
            if (same.Count != 1) throw new KeyNotFoundException($"{same.Count} methods fit");
            var def = t.R.GetMethodDefinition(same[0]);
            EntityHandle owner = Ref(t.R, t.H);
            if (m.Owner.Args.Length > 0) { var b = new BlobBuilder(); Encode(m.Owner, new BlobEncoder(b).TypeSpecificationSignature()); owner = _m.AddTypeSpecification(_m.GetOrAddBlob(b)); }
            var sig = def.DecodeSignature(this, t.R); var sb = new BlobBuilder();
            new BlobEncoder(sb).MethodSignature(sig.Header.CallingConvention, sig.GenericParameterCount, sig.Header.IsInstance).Parameters(sig.ParameterTypes.Length, x => Return(x, sig.ReturnType), x => { foreach (var a in sig.ParameterTypes) Parameter(x.AddParameter(), a); });
            EntityHandle what = _m.AddMemberReference(owner, _m.GetOrAddString(m.Name), _m.GetOrAddBlob(sb));
            if (m.Args.Length > 0) { var b = new BlobBuilder(); var g = new BlobEncoder(b).MethodSpecificationSignature(m.Args.Length); foreach (var a in m.Args) Encode(a, g.AddArgument()); what = _m.AddMethodSpecification(what, _m.GetOrAddBlob(b)); }
            string group = t.R.GetString(t.R.GetAssemblyDefinition().Name) + ";";
            if (!_groups.TryGetValue(group, out var into)) { var code = new BlobBuilder(); _groups[group] = into = (code, new InstructionEncoder(code)); }
            var il = into.Il; il.OpCode(ILOpCode.Ldtoken); il.Token(what); il.LoadString(_m.GetOrAddUserString("InstrumentationDataStart"));
            foreach (var (at, to, n) in edges)
            {
                il.LoadConstantI4(15); il.LoadConstantI4(at); il.LoadConstantI4(0x182); il.LoadConstantI4(1); il.LoadConstantI4(to);
                if (n <= int.MaxValue) il.LoadConstantI4((int)n); else il.LoadConstantI8(n);
            }
            il.LoadString(_m.GetOrAddUserString("InstrumentationDataEnd")); il.OpCode(ILOpCode.Pop); Done++;
        }
        catch (Exception e) when (e is KeyNotFoundException or BadImageFormatException or NotSupportedException) { Lost.Add($"{m.Text}: {e.Message}"); }
    }

    // Custom modifiers and by-reference types are part of a signature: they are kept in the blob as they are.
    static void Return(ReturnTypeEncoder e, Action<SignatureTypeEncoder> a) => a(new SignatureTypeEncoder(e.Builder));
    static void Parameter(ParameterTypeEncoder e, Action<SignatureTypeEncoder> a) => a(new SignatureTypeEncoder(e.Builder));

    public void Write(string path)
    {
        var bodies = new MethodBodyStreamEncoder(_il); var list = new List<(string Name, int Body)>(); var dictionary = new BlobBuilder(); var all = new InstructionEncoder(dictionary);
        int n = 0; foreach (var (name, g) in _groups) { list.Add(($"Assemblies_{name}_{++n}", bodies.AddMethodBody(g.Il, 8))); all.LoadString(_m.GetOrAddUserString(name)); all.OpCode(ILOpCode.Ldtoken); all.Token(MetadataTokens.MethodDefinitionHandle(n)); all.OpCode(ILOpCode.Pop); }
        list.Add(("AssemblyDictionary", bodies.AddMethodBody(all, 8)));
        var b = new BlobBuilder(); new BlobEncoder(b).MethodSignature().Parameters(0, r => r.Void(), _ => { }); var none = _m.GetOrAddBlob(b);
        foreach (var (name, body) in list) _m.AddMethodDefinition(MethodAttributes.Public | MethodAttributes.Static, MethodImplAttributes.IL, _m.GetOrAddString(name), none, body, MetadataTokens.ParameterHandle(1));
        _m.AddTypeDefinition(default, default, _m.GetOrAddString("<Module>"), default, MetadataTokens.FieldDefinitionHandle(1), MetadataTokens.MethodDefinitionHandle(1));
        _m.AddModule(0, _m.GetOrAddString("diesis.mibc"), _m.GetOrAddGuid(new Guid("6f0d1f0a-3d57-4b51-9d54-2f6c0b6f9a11")), default, default);
        _m.AddAssembly(_m.GetOrAddString("diesis.mibc"), new Version(0, 0, 0, 0), default, default, default, AssemblyHashAlgorithm.None);
        var pe = new ManagedPEBuilder(new PEHeaderBuilder(imageCharacteristics: Characteristics.Dll | Characteristics.ExecutableImage), new MetadataRootBuilder(_m), _il, deterministicIdProvider: _ => new BlobContentId(new Guid("6f0d1f0a-3d57-4b51-9d54-2f6c0b6f9a11"), 1));
        var o = new BlobBuilder(); pe.Serialize(o); File.Delete(path);
        // The compiler reads a compressed profile too. The fixed time keeps the bytes the same for the same counts.
        using var zip = ZipFile.Open(path, ZipArchiveMode.Create); var entry = zip.CreateEntry("diesis.mibc.dll", CompressionLevel.SmallestSize);
        entry.LastWriteTime = new DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan.Zero); using var packed = entry.Open(); packed.Write(o.ToArray());
    }

    sealed class Counter : ISignatureTypeProvider<int, int>
    {
        public int GetArrayType(int e, ArrayShape s) => 0; public int GetByReferenceType(int e) => 0; public int GetFunctionPointerType(MethodSignature<int> s) => 0; public int GetGenericInstantiation(int g, ImmutableArray<int> a) => 0;
        public int GetGenericMethodParameter(int c, int i) => 0; public int GetGenericTypeParameter(int c, int i) => 0; public int GetModifiedType(int m, int u, bool r) => 0; public int GetPinnedType(int e) => 0; public int GetPointerType(int e) => 0;
        public int GetPrimitiveType(PrimitiveTypeCode t) => 0; public int GetSZArrayType(int e) => 0; public int GetTypeFromDefinition(MetadataReader r, TypeDefinitionHandle h, byte k) => 0; public int GetTypeFromReference(MetadataReader r, TypeReferenceHandle h, byte k) => 0;
        public int GetTypeFromSpecification(MetadataReader r, int c, TypeSpecificationHandle h, byte k) => 0;
    }

    public Action<SignatureTypeEncoder> GetArrayType(Action<SignatureTypeEncoder> e, ArrayShape s) => throw new NotSupportedException("array");
    public Action<SignatureTypeEncoder> GetByReferenceType(Action<SignatureTypeEncoder> e) => x => { x.Builder.WriteByte((byte)SignatureTypeCode.ByReference); e(x); };
    public Action<SignatureTypeEncoder> GetFunctionPointerType(MethodSignature<Action<SignatureTypeEncoder>> s) => throw new NotSupportedException("function pointer");
    public Action<SignatureTypeEncoder> GetGenericInstantiation(Action<SignatureTypeEncoder> g, ImmutableArray<Action<SignatureTypeEncoder>> a) => x => { x.Builder.WriteByte((byte)SignatureTypeCode.GenericTypeInstance); g(x); x.Builder.WriteCompressedInteger(a.Length); foreach (var i in a) i(x); };
    public Action<SignatureTypeEncoder> GetGenericMethodParameter(MetadataReader c, int i) => x => x.GenericMethodTypeParameter(i);
    public Action<SignatureTypeEncoder> GetGenericTypeParameter(MetadataReader c, int i) => x => x.GenericTypeParameter(i);
    public Action<SignatureTypeEncoder> GetModifiedType(Action<SignatureTypeEncoder> m, Action<SignatureTypeEncoder> u, bool r) => x => { var t = new BlobBuilder(); m(new SignatureTypeEncoder(t)); var bytes = t.ToArray(); x.Builder.WriteByte((byte)(r ? SignatureTypeCode.RequiredModifier : SignatureTypeCode.OptionalModifier)); x.Builder.WriteBytes(bytes, 1, bytes.Length - 1); u(x); };
    public Action<SignatureTypeEncoder> GetPinnedType(Action<SignatureTypeEncoder> e) => throw new NotSupportedException("pinned");
    public Action<SignatureTypeEncoder> GetPointerType(Action<SignatureTypeEncoder> e) => x => { x.Builder.WriteByte((byte)SignatureTypeCode.Pointer); e(x); };
    public Action<SignatureTypeEncoder> GetPrimitiveType(PrimitiveTypeCode t) => x => x.Builder.WriteByte((byte)t);
    public Action<SignatureTypeEncoder> GetSZArrayType(Action<SignatureTypeEncoder> e) => x => { x.Builder.WriteByte((byte)SignatureTypeCode.SZArray); e(x); };
    public Action<SignatureTypeEncoder> GetTypeFromDefinition(MetadataReader r, TypeDefinitionHandle h, byte k) { var t = Ref(r, h); return x => x.Type(t, k == (byte)SignatureTypeKind.ValueType); }
    public Action<SignatureTypeEncoder> GetTypeFromReference(MetadataReader r, TypeReferenceHandle h, byte k)
    {
        string full = Full(r, h); var t = Named(full); return x => x.Type(t, k == (byte)SignatureTypeKind.ValueType);
        static string Full(MetadataReader r, TypeReferenceHandle h) { var t = r.GetTypeReference(h); string n = r.GetString(t.Name); if (t.ResolutionScope.Kind == HandleKind.TypeReference) return Full(r, (TypeReferenceHandle)t.ResolutionScope) + "+" + n; string s = r.GetString(t.Namespace); return s.Length == 0 ? n : s + "." + n; }
    }
    public Action<SignatureTypeEncoder> GetTypeFromSpecification(MetadataReader r, MetadataReader c, TypeSpecificationHandle h, byte k) => throw new NotSupportedException("specification");
}
