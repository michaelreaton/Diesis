// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Nothing that can admit, change or withdraw a constant is public. What everybody can use of the kernel and of the
/// reader is listed here, and it only reads a file that was read, or makes terms. These tests see the internal members
/// too, so they ask by reflection what everybody else sees.
/// </summary>
public sealed class PublicSurfaceTests
{
    private const BindingFlags Declared = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly;

    private const string Kernel = """
        BinderInfo: Default, Implicit, StrictImplicit, InstImplicit
        ExprArena
        ExprArena.App(ExprId, ExprId) : ExprId
        ExprArena.AppArg(ExprId) : ExprId
        ExprArena.AppFn(ExprId) : ExprId
        ExprArena.BVar(UInt32) : ExprId
        ExprArena.BVarIndex(ExprId) : UInt32
        ExprArena.Binder(ExprId) : BinderInfo
        ExprArena.BinderName(ExprId) : NameId
        ExprArena.BindingBody(ExprId) : ExprId
        ExprArena.BindingDomain(ExprId) : ExprId
        ExprArena.Const(NameId, ReadOnlySpan<LevelId>) : ExprId
        ExprArena.ConstName(ExprId) : NameId
        ExprArena.Forall(NameId, ExprId, ExprId, BinderInfo) : ExprId
        ExprArena.Kind(ExprId) : ExprKind
        ExprArena.Lam(NameId, ExprId, ExprId, BinderInfo) : ExprId
        ExprArena.Let(NameId, ExprId, ExprId, ExprId) : ExprId
        ExprArena.LetBody(ExprId) : ExprId
        ExprArena.LetType(ExprId) : ExprId
        ExprArena.LetValue(ExprId) : ExprId
        ExprArena.Levels : LevelArena
        ExprArena.Literal(ExprId) : LiteralValue
        ExprArena.LooseBVars(ExprId) : UInt32
        ExprArena.NatLit(BigInteger) : ExprId
        ExprArena.Proj(NameId, UInt32, ExprId) : ExprId
        ExprArena.ProjExpr(ExprId) : ExprId
        ExprArena.ProjIndex(ExprId) : UInt32
        ExprArena.Sort(LevelId) : ExprId
        ExprArena.SortLevel(ExprId) : LevelId
        ExprArena.StrLit(String) : ExprId
        ExprArena.StructurallyEqual(ExprId, ExprId) : Boolean
        ExprArena.StructurallyEqualIgnoringBinderInfo(ExprId, ExprId) : Boolean
        ExprId
        ExprId.Value : UInt32
        ExprKind: BVar, FVar, MVar, Sort, Const, App, Lam, ForallE, LetE, Lit, Proj
        LeanProfile
        LeanProfile.Version : String
        LevelArena
        LevelArena.ChildA(LevelId) : LevelId
        LevelArena.Format(LevelId, NameTable) : String
        LevelArena.IsZero(LevelId) : Boolean
        LevelArena.Kind(LevelId) : LevelKind
        LevelArena.Literal(Int32) : LevelId
        LevelId
        LevelId.Value : Int32
        LevelKind: Zero, Succ, Max, IMax, Param, MVar
        LiteralKind: Nat, Str
        LiteralValue
        LiteralValue.AsBigInteger() : BigInteger
        LiteralValue.Kind : LiteralKind
        LiteralValue.Str : String
        NameId
        NameId.Anonymous : NameId
        NameId.IsAnonymous : Boolean
        NameId.Value : Int32
        NameTable
        new ExprArena(LevelArena)
        new ExprId(UInt32)
        new LevelArena()
        new NameTable()
        """;

    private const string Reader = """
        ConstructorInfo
        ConstructorInfo.Name : NameId
        ConstructorInfo.Type : ExprId
        DefinitionSafety: Safe, Unsafe, Partial
        ExportFile
        ExportFile.Count : Int32
        ExportFile.Exprs : ExprArena
        ExportFile.LeanVersion : String
        ExportFile.Names : NameTable
        ExportFile[Int32] : ExportedDeclaration
        ExportedAxiom
        ExportedAxiom.Type : ExprId
        ExportedDeclaration
        ExportedDeclaration.LevelParameterCount : Int32
        ExportedDeclaration.Name : NameId
        ExportedDefinition
        ExportedDefinition.Safety : DefinitionSafety
        ExportedDefinition.Type : ExprId
        ExportedDefinition.Value : ExprId
        ExportedInductive
        ExportedInductive.Constructors : ReadOnlySpan<ConstructorInfo>
        ExportedInductive.Members : ReadOnlySpan<InductiveType>
        ExportedOpaque
        ExportedOpaque.Type : ExprId
        ExportedOpaque.Value : ExprId
        ExportedQuot
        ExportedQuot.Type : ExprId
        ExportedTheorem
        ExportedTheorem.Type : ExprId
        ExportedTheorem.Value : ExprId
        InductiveType
        InductiveType.IsUnsafe : Boolean
        InductiveType.Name : NameId
        InductiveType.NumIndices : UInt32
        InductiveType.NumParams : UInt32
        InductiveType.Type : ExprId
        """;

    private const string SecondOne = """
        SecondAnswer
        SecondAnswer.Declaration : String
        SecondAnswer.Declarations : Int32
        SecondAnswer.Reason : String
        SecondAnswer.Rules : String
        SecondAnswer.Skipped : Int32
        SecondAnswer.Stricter : String
        SecondAnswer.Unfolded : IReadOnlyList<String>
        SecondAnswer.Verdict : SecondVerdict
        SecondKernel
        SecondKernel.Check(Stream, CancellationToken) : SecondAnswer
        SecondVerdict: Accepted, Rejected, CannotFinish
        """;

    /// <summary>
    /// Before a line is added: can it lead into a check, or change something that a check has read? Whoever wants to check a file calls
    /// <c>ProofChecker.Check</c> of <c>Diesis.Kernel</c>, and for more declarations on top of it <c>ProofSession.Check</c>. The second kernel takes a whole file and leaves nothing out, and nobody else
    /// makes an answer of it.
    /// </summary>
    [Theory]
    [InlineData(typeof(ExprArena), Kernel)]
    [InlineData(typeof(ExportFile), Reader)]
    [InlineData(typeof(Second.SecondKernel), SecondOne)]
    public void Everything_that_is_public_is_known(Type type, string known)
    {
        string[] listed = known.ReplaceLineEndings("\n").Split('\n'), found = [.. type.Assembly.GetTypes().Where(static t => t.IsVisible).SelectMany(Describe).Order(StringComparer.Ordinal)];
        Assert.True(found.SequenceEqual(listed), $"new:\n{string.Join('\n', found.Except(listed))}\ngone:\n{string.Join('\n', listed.Except(found))}");
    }

    /// <summary>The comparison checker is for our own programs, and nobody else needs a type of it.</summary>
    [Fact]
    public void The_comparison_checker_has_nothing_public()
        => Assert.DoesNotContain(typeof(Ref.RefChecker).Assembly.GetTypes(), static t => t.IsVisible);

    /// <summary>What is public of the program <c>diesis</c> has an export only after the kernel has accepted it.</summary>
    [Fact]
    public void The_program_hands_out_no_checker()
    {
        Type[] visible = [.. typeof(AcceptedExport).Assembly.GetTypes().Where(static t => t.IsVisible)];
        Assert.Equal(["AcceptedExport", "CheckExport", "Fingerprint", "Fingerprinter", "LeanName", "Program", "SafeText"], visible.Select(static t => t.Name).Order(StringComparer.Ordinal));
        // An object of this class exists after a check only.
        Assert.DoesNotContain(typeof(AcceptedExport).GetConstructors(Declared), IsOpen);
        Assert.Equal(["AcceptedExport.File"], visible.SelectMany(static t => t.GetMembers(Declared).Where(static m => Gives(m) == typeof(ExportFile)).Select(m => $"{t.Name}.{m.Name}")));
    }

    private static Type? Gives(MemberInfo member) => member switch
    {
        PropertyInfo p when IsOpen(p.GetMethod) => p.PropertyType,
        FieldInfo f when f.IsPublic || f.IsFamily || f.IsFamilyOrAssembly => f.FieldType,
        MethodInfo m when IsOpen(m) && !m.IsSpecialName => m.ReturnType,
        _ => null,
    };

    /// <summary>An array or a list that is handed out can be written to by the one who has it, and a setting changes what comes after.</summary>
    [Fact]
    public void Nothing_that_is_public_can_be_written_to()
    {
        static bool CanBeWritten(Type t) => t.IsArray || t.IsPointer || (t.IsGenericType && t.Namespace == "System.Collections.Generic") || t.Name is "Span`1" or "Memory`1" || (t.IsByRef && t.GetElementType() is { } of && of != typeof(void));
        var found = new List<string>();
        foreach (Type t in new[] { typeof(ExprArena), typeof(ExportFile) }.SelectMany(static t => t.Assembly.GetTypes()).Where(static t => t.IsVisible))
        {
            found.AddRange(t.GetMembers(Declared).Where(static m => Gives(m) is { } given && CanBeWritten(given)).Select(m => $"{t.Name}.{m.Name}"));
            found.AddRange(t.GetProperties(Declared).Where(CanBeSet).Select(p => $"{t.Name}.{p.Name}"));
            found.AddRange(t.GetFields(Declared).Where(static f => (f.IsPublic || f.IsFamily) && !f.IsInitOnly && !f.IsLiteral && !f.IsSpecialName).Select(f => $"{t.Name}.{f.Name}"));
        }
        Assert.Empty(found);
    }

    private static bool IsOpen(MethodBase? m) => m is not null && (m.IsPublic || m.IsFamily || m.IsFamilyOrAssembly);

    // One line for the type and one for each of its members. What the compiler writes by itself for a record is left out.
    private static IEnumerable<string> Describe(Type t)
    {
        static bool IsWritten(MemberInfo m) => !m.IsDefined(typeof(System.Runtime.CompilerServices.CompilerGeneratedAttribute), false);
        static string Parameters(MethodBase m) => string.Join(", ", m.GetParameters().Select(static p => (p.IsOut ? "out " : "") + NameOf(p.ParameterType)));
        if (t.IsEnum)
        {
            yield return $"{t.Name}: {string.Join(", ", Enum.GetNames(t))}";
            yield break;
        }

        yield return t.Name;
        foreach (System.Reflection.ConstructorInfo c in t.GetConstructors(Declared).Where(IsOpen)) yield return $"new {t.Name}({Parameters(c)})";
        foreach (MethodInfo m in t.GetMethods(Declared).Where(static m => IsOpen(m) && IsWritten(m) && (!m.IsSpecialName || m.Name.StartsWith("op_", StringComparison.Ordinal))))
            yield return $"{t.Name}.{m.Name}({Parameters(m)}) : {NameOf(m.ReturnType)}";
        foreach (PropertyInfo p in t.GetProperties(Declared).Where(static p => IsOpen(p.GetMethod) || IsOpen(p.SetMethod)))
            yield return $"{t.Name}{(p.GetIndexParameters() is [var at] ? $"[{NameOf(at.ParameterType)}]" : "." + p.Name)} : {NameOf(p.PropertyType)}{(CanBeSet(p) ? ", can be set" : "")}";
        foreach (FieldInfo f in t.GetFields(Declared).Where(static f => f.IsPublic || f.IsFamily || f.IsFamilyOrAssembly)) yield return $"{t.Name}.{f.Name} : {NameOf(f.FieldType)}{(f.IsInitOnly || f.IsLiteral ? "" : ", can be set")}";
        foreach (EventInfo e in t.GetEvents(Declared).Where(static e => IsOpen(e.AddMethod))) yield return $"event {t.Name}.{e.Name}";
    }

    // Not what is given once, while an object is made.
    private static bool CanBeSet(PropertyInfo p) => IsOpen(p.SetMethod) && !p.SetMethod!.ReturnParameter.GetRequiredCustomModifiers().Contains(typeof(System.Runtime.CompilerServices.IsExternalInit));

    private static string NameOf(Type t)
        => t.IsByRef ? "ref " + NameOf(t.GetElementType()!)
            : t.IsArray ? NameOf(t.GetElementType()!) + "[]"
            : t.IsGenericType ? t.Name.Split('`')[0] + "<" + string.Join(", ", t.GetGenericArguments().Select(NameOf)) + ">"
            : t.Name;
}
