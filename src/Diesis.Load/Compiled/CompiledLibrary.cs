// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;

namespace Diesis.Load.Compiled;

/// <summary>
/// Compiled modules with everything they import, found by name in some folders, and the constants
/// they hold.
/// </summary>
internal sealed class CompiledLibrary(IReadOnlyList<string> folders) : IDisposable
{
    private readonly Dictionary<string, CompiledModule> _byName = new(StringComparer.Ordinal);
    private readonly List<CompiledModule> _modules = [];
    private CompiledModule? _first;
    private readonly OpenFiles _openFiles = new();

    // Every constant by the hash of its name; the next one with the same hash follows.
    private readonly List<(int Module, int Number, int Next)> _places = [];
    private readonly Dictionary<ulong, int> _byHash = [];
    private int _indexed;

    // By the number of a name: the place of its constant plus one, or -1 when there is none.
    private readonly List<int> _found = [];

    public CompiledNames Names { get; } = new();

    /// <summary>Where modules are looked for.</summary>
    public IReadOnlyList<string> Folders => folders;

    public IReadOnlyList<CompiledModule> Modules => _modules;

    /// <summary>The Lean of the project, when there is one. No module of another Lean is then opened.</summary>
    public (string Version, string Commit)? ProjectLean { get; set; }

    /// <summary>The Lean that compiled the modules. All of them come from the same one.</summary>
    public string LeanVersion => First.LeanVersion;

    public string LeanGitHash => First.LeanGitHash;

    private CompiledModule First => _first ?? throw new InvalidOperationException("No module was loaded.");

    public CompiledModule? Module(string name) => _byName.GetValueOrDefault(name);

    /// <summary>Whether this kernel has the rules of a Lean version, told by the commit it was built from, and may be used for it.</summary>
    public static bool IsForThisKernel(string version, string commit) => LeanProfile.Reads(version, commit);

    /// <summary>The version that the caller asked for with <c>--lean</c>, or null.</summary>
    public static string? AskedFor => LeanProfile.AskedFor;

    /// <summary>
    /// Opens a module and everything it imports. The modules are kept in the order in which Lean
    /// loads them, each after those it imports, because of two proofs of one theorem Lean takes the last.
    /// </summary>
    /// <exception cref="CompiledFileException">A module is damaged, missing, or there twice.</exception>
    public CompiledModule Load(string name)
    {
        if (_byName.TryGetValue(name, out CompiledModule? loaded)) return loaded;
        var waiting = new Stack<(CompiledModule Module, int Next)>();
        var underWay = new HashSet<string>(StringComparer.Ordinal) { name };
        waiting.Push((Open(name, null), 0));
        while (waiting.TryPop(out (CompiledModule Module, int Next) top))
        {
            CompiledValue imports = top.Module.Imports;
            if (top.Next == imports.ArrayLength())
            {
                _modules.Add(top.Module);
                underWay.Remove(top.Module.Name);
                continue;
            }
            waiting.Push((top.Module, top.Next + 1));
            CompiledValue import = imports.Element(top.Next);
            import.Expect("import", 0, 1, 3);
            string imported = Names.Joined(Names.Of(import.Pointer(0)), '.');
            if (underWay.Contains(imported)) throw top.Module.Damaged($"it imports {imported}, which imports it");
            if (_byName.ContainsKey(imported)) continue;
            underWay.Add(imported);
            waiting.Push((Open(imported, top.Module), 0));
        }
        return _byName[name];
    }

    private CompiledModule Open(string name, CompiledModule? from)
    {
        CompiledModule module = CompiledModule.Open(name, Find(name, from), _openFiles);
        _byName.Add(name, module);
        if (ProjectLean is var (version, commit) && (module.LeanVersion != version || module.LeanGitHash != commit))
            throw module.Damaged($"it was compiled by Lean {module.LeanVersion} ({module.LeanGitHash}), and the project has Lean {version} ({commit})");
        _first ??= module;
        return module.LeanVersion == LeanVersion && module.LeanGitHash == LeanGitHash
            ? module
            : throw module.Damaged($"it was compiled by Lean {module.LeanVersion} ({module.LeanGitHash}), and {_first.Path} by Lean {LeanVersion} ({LeanGitHash})");
    }

    private string Find(string name, CompiledModule? from)
    {
        // A name becomes a path here, so it may not lead out of the folder.
        string[] parts = name.Split('.');
        string relative = Path.Combine(parts) + ".olean";
        foreach (string part in parts)
            if (part.Length == 0 || part.AsSpan().ContainsAny('/', '\\', ':') || part.Contains('\0', StringComparison.Ordinal))
                throw Missing($"'{name}' is no name of a module");
        string? found = null;
        foreach (string folder in folders)
        {
            string path = Path.Combine(folder, relative);
            if (!File.Exists(path)) continue;
            if (found is not null) throw new CompiledFileException(path, $"the module {name} is also in {found}, and only one of them can be meant");
            found = path;
        }
        return found ?? throw Missing($"the compiled module {name} is in none of the folders {string.Join(", ", folders)}");

        CompiledFileException Missing(string reason) => new(from?.Path ?? relative, reason);
    }

    /// <summary>Where the constant with this name is.</summary>
    /// <returns>False when no loaded module has it.</returns>
    /// <exception cref="CompiledFileException">Two modules have it and do not state the same theorem.</exception>
    public bool TryFind(int name, out CompiledModule module, out int number)
    {
        while (_found.Count < Names.Count) _found.Add(0);
        if (_found[name] == 0) _found[name] = Search(name);
        if (_found[name] < 0)
        {
            module = null!;
            number = 0;
            return false;
        }
        (int m, number, _) = _places[_found[name] - 1];
        module = _modules[m];
        return true;
    }

    private int Search(int name)
    {
        Index();
        int found = -1;
        for (int place = _byHash.GetValueOrDefault(Names.HashOf(name), 0); place != 0; place = _places[place - 1].Next)
        {
            (int m, int number, _) = _places[place - 1];
            if (Names.Of(_modules[m].ConstantName(number)) != name) continue;
            // The last module comes first here.
            if (found > 0) Duplicates.Require(this, name, _modules[m], number, _modules[_places[found - 1].Module], _places[found - 1].Number);
            else found = place;
        }
        while (_found.Count < Names.Count) _found.Add(0);
        return found;
    }

    private void Index()
    {
        if (_indexed == _modules.Count) return;
        for (; _indexed < _modules.Count; _indexed++)
        {
            CompiledModule module = _modules[_indexed];
            for (int i = 0; i < module.ConstantCount; i++)
            {
                CompiledValue name = module.ConstantName(i);
                if (name.IsNumber) throw module.Damaged("it has a constant without a name");
                name.Expect("name", 2, 8);
                ulong hash = name.Data();
                _places.Add((_indexed, i, _byHash.GetValueOrDefault(hash, 0)));
                _byHash[hash] = _places.Count;
            }
        }
        // What was not there may be there now.
        _found.Clear();
        while (_found.Count < Names.Count) _found.Add(0);
    }

    public void Dispose()
    {
        foreach (CompiledModule module in _byName.Values) module.Dispose();
    }
}
