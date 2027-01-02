// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The call that a test project makes in place of a test. It may say that a claim is proved only if the kernel has accepted the file, the theorem says what the test
/// says, and its models are those of the code that is loaded.
/// </summary>
public class CodeProofsTests
{
    private static readonly string ProofPath = CompiledCodeSupport.Fixture($"claims-{LeanProfile.Version}.ndjson.gz");

    internal static readonly CodeProofs Proofs = CodeProofs.Open(ProofPath);

    /// <summary>The same file, of which nothing was asked before.</summary>
    internal static CodeProofs OpenAgain() => CodeProofs.Open(ProofPath);

    private static readonly Lazy<Assembly> Samples = new(static () => Assembly.LoadFrom(CompiledCodeSupport.Samples(true)));

    // These tests let old tests run, also where they run themselves on a build server.
    static CodeProofsTests() => Environment.SetEnvironmentVariable(CodeProofs.RequiredVariable, "0");

    internal static Type Sample(string name) => Samples.Value.GetType("Diesis.Samples." + name, throwOnError: true)!;

    internal static Delegate Method(string name) => Method(Sample("Integers").GetMethod(name)!, null);

    internal static Delegate Method(MethodInfo method, object? self) => method.CreateDelegate(
        System.Linq.Expressions.Expression.GetDelegateType([.. method.GetParameters().Select(static p => p.ParameterType), method.ReturnType]), self);

    internal static (string States, string Print) Agreed(string theorem, Type about) => Asked(ProofPath, new CodeClaim { Theorem = theorem, States = "", Fingerprint = "", AboutTypes = [about] });

    private static CodeClaim Sign(string? states = null, string? fingerprint = null, Action<string>? otherwise = null, string theorem = "Claims.sign_is_one_of_three", string method = "Sign")
        => new()
        {
            Theorem = theorem,
            States = states ?? """
                ∀ (x : BitVec 32), (Compiled.Diesis.Samples.Integers.Sign x).returns (fun (r : BitVec 32) => r = 1#32 ∨ r = 0#32 ∨ r = 4294967295#32)
                """,
            Fingerprint = fingerprint ?? Agreed(theorem).Print,
            About = [Method(method)],
            Otherwise = otherwise,
        };

    /// <summary>What the test has to say, as the failing test itself prints it.</summary>
    internal static (string States, string Print) Agreed(string theorem, string method = "Sign")
        => Asked(ProofPath, new CodeClaim { Theorem = theorem, States = "", Fingerprint = "", About = [Method(method)] });

    private static (string States, string Print) Asked(string path, CodeClaim claim)
    {
        ClaimResult result = (path == ProofPath ? Proofs : CodeProofs.Open(path)).Check(claim);
        Assert.Equal(ClaimStatus.NotProved, result.Status);
        string[] parts = result.Message.Split("\"\"\"");
        Assert.True(parts.Length == 3, result.Message);
        return (parts[1].Trim(), parts[2].Split('"')[1]);
    }

    [Fact]
    public void A_claim_is_proved_when_the_theorem_the_statement_and_the_code_belong_together()
    {
        Action<string> fails = Old("SignAndFail");
        Assert.Throws<InvalidOperationException>(() => fails(""));
        Assert.Equal(ClaimStatus.Proved, Proofs.Verify(Sign(otherwise: fails)).Status);
    }

    [Fact]
    public void A_failing_test_prints_the_statement_that_it_has_to_have()
    {
        (string states, string print) = Agreed("Claims.xor_is_one_of", "XorBool");
        Assert.Equal("∀ (a b : Bool), Compiled.Diesis.Samples.Integers.XorBool a b = Dotnet.Outcome.value Bool.true ↔ Claims.OneOf a b\n"
            + "where Claims.OneOf : Bool → Bool → Prop := fun (a b : Bool) => a ≠ b", states);
        ClaimResult result = Proofs.Check(new CodeClaim
        {
            Theorem = "Claims.xor_is_one_of", States = states.Replace(" ", "\r\n  ", StringComparison.Ordinal), Fingerprint = print, About = [Method("XorBool")],
        });
        Assert.Equal(ClaimStatus.Proved, result.Status);
    }

    /// <summary>What <c>diesis --claims</c> prints is a whole test. Only the old one is missing.</summary>
    [Fact]
    public void A_claim_is_printed_as_a_test_to_paste()
    {
        StatementAboutCode statement = ProofFile.Check(ProofPath).Proof!.Statement("Claims.xor_is_one_of")!;
        Assert.Equal($$""""
            // About Diesis.Samples.Integers.XorBool
            [Fact]
            public void Claims_xor_is_one_of() => Proofs.Verify(new CodeClaim
            {
                Theorem = "Claims.xor_is_one_of",
                States = """
                    ∀ (a b : Bool), Compiled.Diesis.Samples.Integers.XorBool a b = Dotnet.Outcome.value Bool.true ↔ Claims.OneOf a b
                    where Claims.OneOf : Bool → Bool → Prop := fun (a b : Bool) => a ≠ b
                    """,
                Fingerprint = "{{statement.Fingerprint}}",
                AboutTypes = [typeof(Diesis.Samples.Integers)],   // or About = [Type.Method], AboutNames = ["Namespace.Type.Method"]
                Otherwise = _ => OldTest(),
            });

            """".ReplaceLineEndings("\n"), ClaimsCommand.Text("Claims.xor_is_one_of", statement));
    }

    /// <summary>The definitions come in the order of the proof file. That is another one as soon as the file has one more theorem.</summary>
    [Theory]
    [InlineData("P a where A := 1 where B := 2", "P a\n  where B := 2\n  where A := 1", true)]
    [InlineData("P a where A := 1 where B := 2", "P a where A := 1", false)]
    [InlineData("P a where A := 1 where B := 2", "P a where A := 1 where B := 1", false)]
    [InlineData("P a where A := 1", "P b where A := 1", false)]
    [InlineData("P a where A := 1", "A := 1 where P a", false)]
    public void The_definitions_behind_a_statement_have_no_fixed_order(string one, string other, bool same) => Assert.Equal(same, CodeProofs.SameText(one, other));

    /// <summary>A theorem can speak about a type without any of its methods. The test has to name that type and not what stands before its name.</summary>
    [Theory]
    [InlineData("Claims.counters_count", "[typeof(Diesis.Samples.Counter)]")]
    [InlineData("Claims.length_of_one", "[typeof(Diesis.Samples.Range)]")]
    [InlineData("Claims.sign_is_one_of_three", "[typeof(Diesis.Samples.Integers)]")]
    public void A_printed_test_names_the_types_that_the_claim_is_about(string theorem, string types)
        => Assert.Contains($"AboutTypes = {types},", ClaimsCommand.Text(theorem, ProofFile.Check(ProofPath).Proof!.Statement(theorem)!), StringComparison.Ordinal);

    /// <summary>Whoever asks for the tests of a whole file wants what was proved, and not each step to it.</summary>
    [Fact]
    public void No_test_is_printed_for_a_theorem_that_another_one_uses()
    {
        ProvedCode proof = ProofFile.Check(ProofPath).Proof!;
        string[] all = [.. proof.TheoremsAboutCode()];
        IReadOnlyList<string> results = proof.WithoutSteps(all);
        Assert.Contains("Claims.a_step", all);
        Assert.DoesNotContain("Claims.a_step", results);
        Assert.Contains("Claims.after_a_step", results);
        Assert.Contains("Claims.xor_is_one_of", results);
    }

    [Theory]
    [InlineData("∀ (x : BitVec 32), (Compiled.Diesis.Samples.Integers.Sign x).returns (fun (r : BitVec 32) => r = 1#32 ∨ r = 0#32)", null)]
    [InlineData(null, "0000000000000000000000000000000000000000000000000000000000000000")]
    public void Another_statement_than_the_one_agreed_on_is_not_proved(string? states, string? fingerprint)
    {
        bool ran = false;
        CodeClaim claim = Sign(states, fingerprint, _ => ran = true);
        Assert.Contains("does not state what the test says", Assert.Throws<CodeProofException>(() => Proofs.Verify(claim)).Message, StringComparison.Ordinal);
        // The old test says nothing about a wrong proof.
        Assert.False(ran);
    }

    [Fact]
    public void When_the_code_has_changed_the_old_test_runs_and_is_told_what_is_different()
    {
        (string states, string print) = Agreed("Claims.midpoint_of_itself", "Midpoint");
        string? told = null;
        var claim = new CodeClaim { Theorem = "Claims.midpoint_of_itself", States = states, Fingerprint = print, About = [Method("Midpoint")], Otherwise = why => told = why };
        Assert.Equal(ClaimStatus.CodeChanged, Proofs.Verify(claim).Status);
        Assert.Contains("Diesis.Samples.Integers.Midpoint(int a, int b)", told, StringComparison.Ordinal);
        Assert.Contains("a + b", told, StringComparison.Ordinal);
        Assert.Contains("signExtend 64", told, StringComparison.Ordinal);

        claim = new CodeClaim { Theorem = claim.Theorem, States = states, Fingerprint = print, About = claim.About };
        Assert.Throws<CodeProofException>(() => Proofs.Verify(claim));
    }

    /// <summary>A proof that does not fit the code any more must not look like one, also when the old test passes.</summary>
    [Fact]
    public void An_old_test_that_passes_in_place_of_a_proof_leaves_a_note()
    {
        const string Test = nameof(An_old_test_that_passes_in_place_of_a_proof_leaves_a_note);
        string folder = Path.Combine(AppContext.BaseDirectory, "diesis-not-proved");
        string[] Notes() => Directory.Exists(folder) ? [.. Directory.GetFiles(folder, "*.txt").Select(File.ReadAllText).Where(static n => n.Contains(Test, StringComparison.Ordinal))] : [];
        if (Directory.Exists(folder)) Directory.Delete(folder, recursive: true);
        (string states, string print) = Agreed("Claims.midpoint_of_itself", "Midpoint");
        string[] before = [];
        var claim = new CodeClaim { Theorem = "Claims.midpoint_of_itself", States = states, Fingerprint = print, About = [Method("Midpoint")], Otherwise = _ => before = Notes() };

        Proofs.Verify(Sign());
        Assert.Empty(Notes());
        Proofs.Verify(claim);
        string note = Assert.Single(Notes());
        Assert.StartsWith($"NOT PROVED: Claims.midpoint_of_itself is not proved for this code, and the old test ran instead, in {Test}. `int Diesis.Samples.Integers.Midpoint(int a, int b)` is not the code",
            note, StringComparison.Ordinal);
        Assert.Equal(1, note.Count(static c => c == '\n'));
        // It is there before the old test begins, which may never end.
        Assert.Equal([note], before);
        // What makes warnings of the notes looks into this folder.
        string targets = File.ReadAllText(CompiledCodeSupport.Fixture("Diesis.Proving.targets")), warning = File.ReadAllText(CompiledCodeSupport.Fixture("NotProvedWarning.cs"));
        Assert.Contains("$(TargetDir)diesis-not-proved/*.txt", targets, StringComparison.Ordinal);
        // A test program that runs itself shows those of its own process, so that two runs at once do not take them from each other.
        Assert.Contains(note.TrimEnd(), Assert.IsType<string[]>(AppDomain.CurrentDomain.GetData(NotProvedNote.Data)));
        Assert.Contains($"GetData(\"{NotProvedNote.Data}\")", warning, StringComparison.Ordinal);
        Assert.DoesNotContain("System.IO", warning, StringComparison.Ordinal);
        Assert.Contains("<TypeFullName>Diesis.Proving.TestingPlatform.NotProvedWarning</TypeFullName>", targets, StringComparison.Ordinal);
        Assert.Contains("namespace Diesis.Proving.TestingPlatform", warning, StringComparison.Ordinal);
    }

    /// <summary>On a build server nobody sees that the old test has run in place of a proof.</summary>
    [Fact]
    public void Where_proofs_are_required_the_old_test_does_not_run_in_their_place()
    {
        (string states, string print) = Agreed("Claims.midpoint_of_itself", "Midpoint");
        var claim = new CodeClaim
        {
            Theorem = "Claims.midpoint_of_itself", States = states, Fingerprint = print, About = [Method("Midpoint")], Otherwise = static _ => Assert.Fail("The old test has run."),
        };
        Environment.SetEnvironmentVariable(CodeProofs.RequiredVariable, "1");
        try
        {
            string message = Assert.Throws<CodeProofException>(() => Proofs.Verify(claim)).Message;
            Assert.Contains("Diesis.Samples.Integers.Midpoint(int a, int b)", message, StringComparison.Ordinal);
            Assert.Contains("DIESIS_PROOFS_REQUIRED is set", message, StringComparison.Ordinal);
            Assert.Equal(ClaimStatus.Proved, Proofs.Verify(Sign()).Status);
        }
        finally
        {
            Environment.SetEnvironmentVariable(CodeProofs.RequiredVariable, "0");
        }
    }

    /// <summary>A build server says that it is one, so nobody has to remember a setting.</summary>
    [Theory]
    [InlineData("CI", "true", null, true)]
    [InlineData("CI", "True", "", true)]
    [InlineData("TF_BUILD", "True", null, true)]
    [InlineData("CI", "true", "0", false)]
    [InlineData("CI", "false", null, false)]
    [InlineData("CI", null, null, false)]
    [InlineData("CI", "false", "1", true)]
    public void On_a_build_server_the_old_test_does_not_run_in_place_of_a_proof(string server, string? value, string? required, bool isRequired)
    {
        string?[] before = [Environment.GetEnvironmentVariable("CI"), Environment.GetEnvironmentVariable("TF_BUILD")];
        (string states, string print) = Agreed("Claims.midpoint_of_itself", "Midpoint");
        bool ran = false;
        var claim = new CodeClaim { Theorem = "Claims.midpoint_of_itself", States = states, Fingerprint = print, About = [Method("Midpoint")], Otherwise = _ => ran = true };
        try
        {
            Environment.SetEnvironmentVariable("CI", null);
            Environment.SetEnvironmentVariable("TF_BUILD", null);
            Environment.SetEnvironmentVariable(server, value);
            Environment.SetEnvironmentVariable(CodeProofs.RequiredVariable, required);
            if (isRequired) Assert.Contains(required == "1" ? "DIESIS_PROOFS_REQUIRED is set" : $"{server} is set", Assert.Throws<CodeProofException>(() => Proofs.Verify(claim)).Message, StringComparison.Ordinal);
            else Assert.Equal(ClaimStatus.CodeChanged, Proofs.Verify(claim).Status);
            Assert.Equal(!isRequired, ran);
        }
        finally
        {
            Environment.SetEnvironmentVariable("CI", before[0]);
            Environment.SetEnvironmentVariable("TF_BUILD", before[1]);
            Environment.SetEnvironmentVariable(CodeProofs.RequiredVariable, "0");
        }
    }

    /// <summary>The first thing that goes wrong in a new project. The message has to say what to do.</summary>
    [Fact]
    public void A_proof_file_that_is_not_there_says_how_to_make_it()
    {
        string message = Assert.Throws<FileNotFoundException>(() => Diesis.Proving.Proofs.Verify(Sign())).Message;
        Assert.Contains(Path.Combine(AppContext.BaseDirectory, "proofs.ndjson.gz"), message, StringComparison.Ordinal);
        Assert.Contains("diesis --prove Proofs", message, StringComparison.Ordinal);
        // The build file of the package copies the file of this name.
        Assert.Contains("$(MSBuildProjectDirectory)/Proofs/proofs.ndjson.gz", File.ReadAllText(CompiledCodeSupport.Fixture("Diesis.Proving.targets")), StringComparison.Ordinal);
    }

    // ---- two kernels ------------------------------------------------------------------------------

    [Fact]
    public void Both_kernels_have_to_accept_a_proof()
    {
        ClaimResult result = Proofs.Check(Sign());
        Assert.Equal((ClaimStatus.Proved, 2), (result.Status, result.Kernels));
        Assert.Contains("Both kernels of Diesis have checked the proofs.", result.Message, StringComparison.Ordinal);

        // The first kernel judges the right file, and the second one, which reads last, a file with a wrong proof.
        static Stream Right() => new GZipStream(File.OpenRead(ProofPath), CompressionMode.Decompress);
        int opened = 0;
        AcceptedExport accepted = AcceptedExport.Check("proofs", () =>
        {
            opened++;
            return Right();
        }, out string reason) ?? throw new InvalidOperationException(reason);
        Assert.True(accepted.CheckedTwice, accepted.SecondOpinion);
        byte[] wrong = [];
        WithChanged(OtherProof, path => wrong = File.ReadAllBytes(path));
        int last = opened;
        opened = 0;
        Assert.Null(AcceptedExport.Check("proofs", () => ++opened == last ? new MemoryStream(wrong) : Right(), out reason));
        Assert.Equal(last, opened);
        Assert.Contains("The two kernels of Diesis do not agree.", reason, StringComparison.Ordinal);
    }

    /// <summary>One proof in place of another.</summary>
    private static string OtherProof(string text)
    {
        string[] theorems = [.. text.Split('\n').Where(static l => l.Contains("\"thm\"", StringComparison.Ordinal))];
        static string Value(string line) => line[line.LastIndexOf("\"value\":", StringComparison.Ordinal)..];
        return text.Replace(Value(theorems[^1]), Value(theorems[^2]), StringComparison.Ordinal);
    }

    /// <summary>The second kernel is slow, and gives the same answer to the same bytes. So it is asked once for a file, but the first one each time.</summary>
    [Fact]
    public void The_second_kernel_is_asked_once_for_a_file()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-second-").FullName;
        try
        {
            string records = Path.Combine(folder, "records"), copy = Path.Combine(folder, "copy.ndjson");
            File.Copy(ProofPath, copy);
            const string Earlier = "The second one, which is slow, did so on ";
            ProvedCode first = ProofFile.Check(copy, records).Proof!;
            Assert.Equal(2, first.Kernels);
            Assert.DoesNotContain(Earlier, first.CheckedBy, StringComparison.Ordinal);
            string record = Assert.Single(Directory.GetFiles(records));
            ProvedCode again = ProofFile.Check(copy, records).Proof!;
            Assert.Equal(2, again.Kernels);
            Assert.Contains(Earlier + File.ReadAllText(record).Trim(), again.CheckedBy, StringComparison.Ordinal);
            // Without a place for records it is asked each time.
            Assert.DoesNotContain(Earlier, ProofFile.Check(copy).Proof!.CheckedBy, StringComparison.Ordinal);

            // One that says nothing is no record.
            File.WriteAllText(record, "yes");
            Assert.DoesNotContain(Earlier, ProofFile.Check(copy, records).Proof!.CheckedBy, StringComparison.Ordinal);
            Assert.NotEqual("yes", File.ReadAllText(record));

            // Another file has another record, and the first kernel does not ask for one: a wrong proof is refused though there is a record for it.
            WithChanged(OtherProof, wrong =>
            {
                File.Copy(record, Path.Combine(records, new SecondOpinions(records, File.ReadAllBytes(wrong)).Name));
                Assert.NotNull(new SecondOpinions(records, File.ReadAllBytes(wrong)).AcceptedOn);
                (ProvedCode? proof, string reason) = ProofFile.Check(wrong, records);
                Assert.Null(proof);
                Assert.NotEqual("", reason);
            });
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>What a build server says rests on nothing that an earlier run has left.</summary>
    [Fact]
    public void On_a_build_server_both_kernels_check_in_every_run()
    {
        const string Earlier = "The second one, which is slow, did so on ";
        string? before = Environment.GetEnvironmentVariable("CI"), azure = Environment.GetEnvironmentVariable("TF_BUILD");
        try
        {
            Environment.SetEnvironmentVariable("CI", null);
            Environment.SetEnvironmentVariable("TF_BUILD", null);
            Assert.Equal(2, CodeProofs.Open(ProofPath).Check(Sign()).Kernels);
            Assert.Contains(Earlier, CodeProofs.Open(ProofPath).Check(Sign()).Message, StringComparison.Ordinal);
            Environment.SetEnvironmentVariable("CI", "true");
            ClaimResult result = CodeProofs.Open(ProofPath).Check(Sign());
            Assert.Equal(2, result.Kernels);
            Assert.DoesNotContain(Earlier, result.Message, StringComparison.Ordinal);
        }
        finally
        {
            Environment.SetEnvironmentVariable("CI", before);
            Environment.SetEnvironmentVariable("TF_BUILD", azure);
        }
        // The build file of the package has the same name for the folder.
        Assert.Contains("Proofs/.lake/diesis/" + SecondOpinions.Folder + "/*.txt", File.ReadAllText(CompiledCodeSupport.Fixture("Diesis.Proving.targets")), StringComparison.Ordinal);
    }

    /// <summary>A build server that keeps a folder from run to run may ask the second kernel once for a file. Everything else is as before.</summary>
    [Fact]
    public void A_build_server_with_a_folder_for_records_asks_the_second_kernel_once()
    {
        const string Earlier = "The second one, which is slow, did so on ";
        string? before = Environment.GetEnvironmentVariable("CI"), folderBefore = Environment.GetEnvironmentVariable(CodeProofs.RecordsVariable);
        string folder = Directory.CreateTempSubdirectory("diesis-records-").FullName;
        // Made before the folder is named: the first claim of all has the same file checked, and that would leave the record already.
        CodeClaim claim = Sign();
        try
        {
            string records = Path.Combine(folder, "records");
            Environment.SetEnvironmentVariable("CI", "true");
            Environment.SetEnvironmentVariable(CodeProofs.RecordsVariable, records);
            ClaimResult first = CodeProofs.Open(ProofPath).Check(claim), second = CodeProofs.Open(ProofPath).Check(claim);
            Assert.Equal((ClaimStatus.Proved, 2), (first.Status, first.Kernels));
            Assert.DoesNotContain(Earlier, first.Message, StringComparison.Ordinal);
            Assert.Equal((ClaimStatus.Proved, 2), (second.Status, second.Kernels));
            Assert.Contains(Earlier, second.Message, StringComparison.Ordinal);
            string record = Assert.Single(Directory.GetFiles(records));

            // A record under the name of a wrong file does not make it right: the first kernel checks it all the same.
            WithChanged(OtherProof, wrong =>
            {
                File.Copy(record, Path.Combine(records, new SecondOpinions(records, File.ReadAllBytes(wrong)).Name));
                Assert.Equal(ClaimStatus.NotProved, CodeProofs.Open(wrong).Check(claim).Status);
            });

            // A path that begins somewhere else in each run would keep nothing, and nobody would notice.
            Environment.SetEnvironmentVariable(CodeProofs.RecordsVariable, "records");
            Assert.Contains(CodeProofs.RecordsVariable, Assert.Throws<CodeProofException>(() => CodeProofs.Open(ProofPath).Check(claim)).Message, StringComparison.Ordinal);
        }
        finally
        {
            Environment.SetEnvironmentVariable("CI", before);
            Environment.SetEnvironmentVariable(CodeProofs.RecordsVariable, folderBefore);
            Directory.Delete(folder, recursive: true);
        }
    }

    // ---- methods named by a text ------------------------------------------------------------------

    private static ClaimResult AboutNames(params string[] names)
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        var claim = new CodeClaim
        {
            Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, AboutNames = names, Otherwise = static _ => Assert.Fail("The old test has run."),
        };
        ClaimResult result = Proofs.Check(claim);
        if (result.Status is ClaimStatus.NotProved) Assert.Equal(result.Message, Assert.Throws<CodeProofException>(() => Proofs.Verify(claim)).Message);
        return result;
    }

    [Theory]
    [InlineData("Diesis.Samples.Integers.Sign, Diesis.Samples")]
    [InlineData("Diesis.Samples.Integers.Sign(int),Diesis.Samples")]
    [InlineData("Diesis.Samples.Integers.Sign ( int ) , Diesis.Samples")]
    public void A_claim_can_name_a_method_by_a_text(string name)
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        CodeClaim Claim(Action<string>? otherwise) => new() { Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, AboutNames = [name], Otherwise = otherwise };
        Assert.Equal(ClaimStatus.Proved, Proofs.Verify(Claim(null)).Status);
        Assert.Equal(ClaimStatus.Proved, Proofs.Verify(Claim(Old("Sign"))).Status);
        Assert.Equal(["Diesis.Samples.Integers.Midpoint(int, int)"], LeftOut(Proofs.Check(Claim(Old("SignAndMidpoint")))));
    }

    /// <summary>The theorem speaks about a second method of the same class, which the claim does not name.</summary>
    [Fact]
    public void A_claim_that_names_methods_by_texts_alone_finds_the_others_beside_them()
    {
        (string states, string print) = Agreed("Claims.guarded_throws", "Guarded");
        ClaimResult result = Proofs.Check(new CodeClaim { Theorem = "Claims.guarded_throws", States = states, Fingerprint = print, AboutNames = ["Diesis.Samples.Integers.Require, Diesis.Samples"] });
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
    }

    /// <summary>The class is internal in .NET, so no test can name it in C#. That the theorem is about another method shows that the right one was found.</summary>
    [Theory]
    [InlineData("System.Collections.HashHelpers.FastMod, System.Private.CoreLib")]
    [InlineData("System.Collections.HashHelpers.FastMod(uint, uint, ulong), System.Private.CoreLib")]
    public void A_method_of_an_internal_class_of_dotnet_can_be_named(string name)
        => Assert.Contains("says nothing about Compiled.System.Collections.HashHelpers.FastMod.", AboutNames(name).Message, StringComparison.Ordinal);

    [Theory]
    [InlineData("Diesis.Samples.Integers.Sing, Diesis.Samples", "There is no method Diesis.Samples.Integers.Sing, Diesis.Samples.")]
    [InlineData("Diesis.Samples.Integers.Sign(long), Diesis.Samples", "There is no method")]
    [InlineData("Diesis.Samples.Integers.Sign, Diesis.Sample", "There is no method")]
    [InlineData("Diesis.Samples.Integers.Sign, ", "There is no method")]
    [InlineData("Integers.Sign, Diesis.Samples", "There is no method")]
    [InlineData("System.Collections.HashHelpers.FastMode", "in the assemblies that this program can load")]
    [InlineData("Sign", "There is no method Sign")]
    [InlineData("", "There is no method")]
    [InlineData("System.Math.Sign, System.Private.CoreLib", "\"System.Math.Sign(int), System.Private.CoreLib\"")]
    [InlineData("System.Math.Sign", "can be any of these")]
    [InlineData("Diesis.Samples.Either.Of, Diesis.Samples", "has type parameters")]
    public void A_name_that_fits_no_method_or_several_is_an_error_and_no_old_test_runs(string name, string message)
    {
        ClaimResult result = AboutNames(name);
        Assert.Equal(ClaimStatus.NotProved, result.Status);
        Assert.Contains(message, result.Message, StringComparison.Ordinal);
    }

    // ---- the account of a project ----------------------------------------------------------------

    /// <summary>What <c>diesis --proved</c> writes about a folder.</summary>
    private static (int Exit, string Output, string Error) Account(string folder, bool all, params string[] assemblies)
    {
        var output = new StringWriter { NewLine = "\n" };
        var error = new StringWriter { NewLine = "\n" };
        int exit = new ProvedCommand(output, error).Write(folder, assemblies, all);
        return (exit, output.ToString(), error.ToString());
    }

    private static void WithReport(Action<string> then)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-proofs-").FullName;
        Environment.SetEnvironmentVariable(CodeProofs.ReportVariable, folder);
        try
        {
            then(folder);
        }
        finally
        {
            Environment.SetEnvironmentVariable(CodeProofs.ReportVariable, null);
            Directory.Delete(folder, recursive: true);
        }
    }

    [Fact]
    public void The_account_says_what_is_proved_what_the_old_tests_took_and_what_only_tests_look_at() => WithReport(folder =>
    {
        string? told = null;
        Proofs.Verify(Sign(otherwise: Old("Sign") + (why => told = why)));
        Assert.Contains("The old test runs too", told, StringComparison.Ordinal);

        (int exit, string output, string error) = Account(folder, false, CompiledCodeSupport.Samples(true));
        Assert.Equal((CheckExport.ExitAccepted, ""), (exit, error));
        Assert.StartsWith("1 of 1 claim proved for the code that was loaded.\n  Both kernels of Diesis have checked the proofs.\n", output, StringComparison.Ordinal);
        Assert.Contains("\nMeasured in the run of ", output, StringComparison.Ordinal);
        Assert.Contains("1 old test ", output, StringComparison.Ordinal);
        Assert.Contains("\n  1 in the statement of a theorem.\n", output, StringComparison.Ordinal);
        Assert.Contains("a model and no theorem, so only tests look at them:\n", output, StringComparison.Ordinal);
        Assert.Contains("\n    Diesis.Samples.Money: new(int, Diesis.Samples.Kind), new(int), ", output, StringComparison.Ordinal);
        Assert.Contains(" because of a generic method or type without its type arguments\n", output, StringComparison.Ordinal);
        // What the compiler has written is nobody's work.
        Assert.DoesNotContain("Diesis.Samples.Point: get_Across", output, StringComparison.Ordinal);

        (exit, output, _) = Account(folder, true, CompiledCodeSupport.Samples(true));
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("\n    ∀ (x : BitVec 32), (Compiled.Diesis.Samples.Integers.Sign x).returns ", output, StringComparison.Ordinal);
        Assert.Contains("in the statement of a theorem:\n    Diesis.Samples.Integers.Sign(int)\n", output, StringComparison.Ordinal);
        Assert.Contains("\n    Diesis.Samples.Refused.Itself(int): a method that calls itself\n", output, StringComparison.Ordinal);
    });

    /// <summary>A theorem is about one build. Another one may have other code.</summary>
    [Fact]
    public void The_account_of_another_build_has_no_theorem() => WithReport(folder =>
    {
        Proofs.Verify(Sign(), "Of_the_sign");
        (int exit, string output, _) = Account(folder, false, CompiledCodeSupport.Samples(false));
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("No theorem is about this build of it.", output, StringComparison.Ordinal);
        Assert.DoesNotContain("in the statement of a theorem", output, StringComparison.Ordinal);
        Assert.DoesNotContain("Measured in the run of", output, StringComparison.Ordinal);
    });

    /// <summary>The kernel and the old test disagree: one of the three has to be looked at, and nobody may miss it.</summary>
    [Fact]
    public void An_old_test_that_fails_beside_its_proof_is_an_error_when_the_report_is_made() => WithReport(folder =>
    {
        CodeClaim claim = Sign(otherwise: Old("SignAndFail"));
        CodeProofException problem = Assert.Throws<CodeProofException>(() => Proofs.Verify(claim));
        Assert.Contains("is proved for the code that is loaded, and the old test fails.", problem.Message, StringComparison.Ordinal);
        Assert.IsType<InvalidOperationException>(problem.InnerException);
        (int exit, string output, _) = Account(folder, false);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.StartsWith("0 of 1 claim proved", output, StringComparison.Ordinal);
        Assert.Contains("Claims.sign_is_one_of_three is proved, and its old test in An_old_test_that_fails_beside_its_proof_is_an_error_when_the_report_is_made fails: ", output, StringComparison.Ordinal);
    });

    [Fact]
    public void The_account_names_a_claim_that_its_old_test_answers_for() => WithReport(folder =>
    {
        (string states, string print) = Agreed("Claims.midpoint_of_itself", "Midpoint");
        bool ran = false;
        var claim = new CodeClaim { Theorem = "Claims.midpoint_of_itself", States = states, Fingerprint = print, About = [Method("Midpoint")], Otherwise = _ => ran = true };
        Assert.Equal(ClaimStatus.CodeChanged, Proofs.Verify(claim).Status);
        Assert.True(ran);
        (int exit, string output, _) = Account(folder, false);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("Claims.midpoint_of_itself in The_account_names_a_claim_that_its_old_test_answers_for is not proved: `int Diesis.Samples.Integers.Midpoint(int a, int b)` is not the code", output, StringComparison.Ordinal);
    });

    [Theory]
    [InlineData("{")]
    [InlineData("[]")]
    [InlineData("{\"kind\":\"diesis claim 1\"}")]
    [InlineData("{\"kind\":\"diesis claim 2\"}")]
    public void What_is_no_record_of_a_claim_is_no_account(string text) => WithReport(folder =>
    {
        Assert.Equal(CheckExport.ExitNoInput, Account(folder, false).Exit);
        File.WriteAllText(Path.Combine(folder, "one.claim.json"), text);
        (int exit, string output, string error) = Account(folder, false);
        Assert.Equal((CheckExport.ExitNoInput, ""), (exit, output));
        Assert.Contains("one.claim.json", error, StringComparison.Ordinal);
    });

    // ---- objects --------------------------------------------------------------------------------

    [Fact]
    public void A_claim_about_the_state_of_an_object_is_proved()
    {
        Type register = Sample("Register");
        (string states, string print) = Agreed("Claims.register_stays_in_its_limit", register);
        Assert.StartsWith("∀ (s : Compiled.Diesis.Samples.Register) (price : BitVec 32), ", states, StringComparison.Ordinal);
        object some = Activator.CreateInstance(register, 5)!;
        ClaimResult result = Proofs.Check(new CodeClaim
        {
            Theorem = "Claims.register_stays_in_its_limit", States = states, Fingerprint = print, About = [Method(register.GetMethod("Add")!, some)], AboutTypes = [register],
        });
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
    }

    [Theory]
    [InlineData("Claims.register_begins_with_nothing", "Register", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.counters_count", "Counter", ClaimStatus.CodeChanged,
        "The `class Diesis.Samples.Counter` is not the one that the proof is about.\n  in the proof: Count : BitVec 64\n  in the code:  Count : BitVec 32")]
    // The fields are the right ones here, but their names read others.
    [InlineData("Claims.length_of_one", "Range", ClaimStatus.CodeChanged, "The `struct Diesis.Samples.Range` is not the one")]
    // A loop, and generic methods of .NET, which only come with the method that has or calls them.
    [InlineData("Claims.afresh_of_nothing", "Basket", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.named_refuses_less_than_nothing", "Integers", ClaimStatus.Proved, "is proved")]
    // The answer of the processor is open in the second one, and the proof has both.
    [InlineData("Claims.upper_half_is_a_quotient", "Processors", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.upper_half_or_no_instruction", "Processors", ClaimStatus.Proved, "is proved")]
    // The helper has a model that is right for the call in the method, and not for every call.
    [InlineData("Claims.both_are_new", "Apart", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.helper_sets_both", "Apart", ClaimStatus.CodeChanged, "two references that may be to one place in Diesis.Samples.Helpers.SetBoth")]
    [InlineData("Claims.helper_sets_both", "Helpers", ClaimStatus.CodeChanged, "For calls where that is not so there is Compiled.Diesis.Samples.Helpers.SetBoth.when, which asks for it in the statement.")]
    [InlineData("Claims.helper_sets_each", "Helpers", ClaimStatus.Proved, "is proved")]
    // What the properties of an interface give is right for steady ones only.
    [InlineData("Claims.a_sale_has_a_limit_always", "Interfaces", ClaimStatus.CodeChanged, "properties of an interface that may not give the same each time in Diesis.Samples.Interfaces.Capped")]
    [InlineData("Claims.a_sale_has_a_limit", "Interfaces", ClaimStatus.Proved, "is proved")]
    // A call of a virtual method is that of the class which the code names, or of the sealed one.
    [InlineData("Claims.the_fee_is_one_always", "Overridden", ClaimStatus.CodeChanged, "a call that may be of another method in Diesis.Samples.Overridden.FeeOf")]
    [InlineData("Claims.the_fee_is_one", "Overridden", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.the_fee_at_night", "Overridden", ClaimStatus.Proved, "is proved")]
    // Texts, and one that differs in the last letter.
    [InlineData("Claims.payments_add_in_any_order", "Payment", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.in_dollars_has_that_currency", "Texts", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.few_refuses_null", "Texts", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.a_dollar_is_a_dollar", "Texts", ClaimStatus.CodeChanged, "`bool Diesis.Samples.Texts.IsDollar(string a)` is not the code that the proof is about.")]
    // What LINQ gives for an order is a definition with lemmas of its own.
    [InlineData("Claims.smallest_come_first", "QueriesInOrder", ClaimStatus.Proved, "is proved")]
    // A table in a static field is compared like the code.
    [InlineData("Claims.no_month_is_longer", "StaticFields", ClaimStatus.Proved, "is proved")]
    [InlineData("Claims.the_table_has_nine", "StaticFields", ClaimStatus.CodeChanged, "`static readonly int[] Diesis.Samples.StaticFields.Two` is not the code that the proof is about.\n  in the proof: (7#32 :: 9#32 :: ")]
    // Proofs from a time when a model left null out.
    [InlineData("Claims.needed_gives_the_length", "Errand", ClaimStatus.CodeChanged, "\n`values` may be null now: C# writes the parameter with a `?`, and the model takes `none` for null. "
        + "What was proved is about calls without null, and is written `Compiled.Diesis.Samples.Errand.Needed (some values)` from now on.")]
    [InlineData("Claims.address_has_a_stamp", "Address", ClaimStatus.CodeChanged, "\n`Stamp` may be null now: C# writes the field with a `?`, and the model has `none` for null. "
        + "What was proved is about objects without null there, and is written with `Stamp := some x`, or with the assumption `s.Stamp = some x`, from now on.")]
    // The code calls the method for int, and the proof is about one that calls the method for uint.
    [InlineData("Claims.of_one_adds_two", "Overloads", ClaimStatus.CodeChanged, "`int Diesis.Samples.Overloads.OfOne(int x)` is not the code that the proof is about.")]
    [InlineData("Claims.sign_is_one_of_three", "Register", ClaimStatus.NotProved, "says nothing about Compiled.Diesis.Samples.Register")]
    public void A_claim_can_name_a_type(string theorem, string type, ClaimStatus status, string message)
    {
        (string states, string print) = Agreed(theorem, Sample(type));
        ClaimResult result = Proofs.Check(new CodeClaim { Theorem = theorem, States = states, Fingerprint = print, AboutTypes = [Sample(type)] });
        Assert.True(result.Message.Contains(message, StringComparison.Ordinal), result.Message);
        Assert.Equal(status, result.Status);
    }

    /// <summary>What must not be one place is a part of the statement, in the names of the code. A definition that asks for another condition is not that of the method.</summary>
    [Fact]
    public void A_statement_about_a_method_that_writes_to_one_of_two_places_says_that_they_are_two()
    {
        const string Theorem = "Claims.helper_sets_each";
        Assert.StartsWith("∀ (a b : Array (BitVec 32)) (apart : Dotnet.DifferentPlaces \"a\" \"b\"), (Compiled.Diesis.Samples.Helpers.SetBoth.when a b", Agreed(Theorem, Sample("Helpers")).States, StringComparison.Ordinal);
        WithChanged(static text => text.Replace("\"strVal\":\"b\"", "\"strVal\":\"a\"", StringComparison.Ordinal), static path =>
        {
            (string states, string print) = Asked(path, new CodeClaim { Theorem = Theorem, States = "", Fingerprint = "", AboutTypes = [Sample("Helpers")] });
            Assert.Contains("Dotnet.DifferentPlaces \"a\" \"a\"", states, StringComparison.Ordinal);
            ClaimResult result = CodeProofs.Open(path).Check(new CodeClaim { Theorem = Theorem, States = states, Fingerprint = print, AboutTypes = [Sample("Helpers")] });
            Assert.Equal(ClaimStatus.CodeChanged, result.Status);
            Assert.Contains("is not the code that the proof is about", result.Message, StringComparison.Ordinal);
        });
    }

    /// <summary>A term can name a field by its place. So the same term says something else when two fields have changed places.</summary>
    [Fact]
    public void The_order_of_the_fields_is_part_of_a_statement()
    {
        const string Theorem = "Claims.length_of_one";
        string before = Agreed(Theorem, Sample("Range")).Print;
        WithChanged(static text => text.Replace("\"Low\"", "\"-\"", StringComparison.Ordinal).Replace("\"High\"", "\"Low\"", StringComparison.Ordinal).Replace("\"-\"", "\"High\"", StringComparison.Ordinal),
            path => Assert.NotEqual(before, Asked(path, new CodeClaim { Theorem = Theorem, States = "", Fingerprint = "", AboutTypes = [Sample("Range")] }).Print));
    }

    /// <summary>
    /// The exporter writes <c>fun {x} => x</c> and <c>fun (x) => x</c> as one term, the first it meets. So a proof file can have a model with other brackets than its text, and it is the same code.
    /// </summary>
    [Fact]
    public void The_brackets_around_a_variable_are_no_other_code()
        => WithChanged(static text => text.Replace("\"lam\":{\"binderInfo\":\"default\"", "\"lam\":{\"binderInfo\":\"implicit\"", StringComparison.Ordinal), static path =>
        {
            ClaimResult result = CodeProofs.Open(path).Check(Sign());
            Assert.True(result.Status == ClaimStatus.Proved, result.Message);
        });

    [Fact]
    public void A_claim_about_nothing_is_an_error_of_the_test()
        => Assert.Throws<ArgumentException>(static () => Proofs.Check(new CodeClaim { Theorem = "Claims.sign_is_one_of_three", States = "", Fingerprint = "" }));

    [Fact]
    public void A_theorem_that_rests_on_an_assumption_is_not_proved()
    {
        ClaimResult result = Proofs.Check(Sign(theorem: "Claims.sign_is_seven", states: "", fingerprint: ""));
        Assert.Equal(ClaimStatus.NotProved, result.Status);
        Assert.Contains("Claims.anything", result.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("Claims.nothing_about_code", "Sign", "says nothing about Compiled.Diesis.Samples.Integers.Sign")]
    [InlineData("Claims.sign_is_one_of_three", "Guarded", "says nothing about Compiled.Diesis.Samples.Integers.Guarded")]
    public void A_theorem_about_something_else_is_not_proved(string theorem, string method, string message)
    {
        (string states, string print) = Agreed(theorem, method);
        ClaimResult result = Proofs.Check(new CodeClaim { Theorem = theorem, States = states, Fingerprint = print, About = [Method(method)] });
        Assert.Equal(ClaimStatus.NotProved, result.Status);
        Assert.Contains(message, result.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_theorem_that_is_missing_is_not_proved()
        => Assert.Contains("no theorem", Proofs.Check(Sign(theorem: "Claims.missing", fingerprint: "")).Message, StringComparison.Ordinal);

    [Fact]
    public void A_file_that_the_kernel_refuses_proves_nothing()
        => WithChanged(OtherProof, static path =>
        {
            ClaimResult result = CodeProofs.Open(path).Check(Sign());
            Assert.Equal(ClaimStatus.NotProved, result.Status);
            Assert.Contains("The kernel does not accept", result.Message, StringComparison.Ordinal);
        });

    /// <summary>
    /// The names in a statement mean what the file says they mean. A file in which <c>bind</c> goes on after an exception has true theorems about other methods.
    /// </summary>
    [Fact]
    public void A_file_with_another_library_proves_nothing_about_our_models()
    {
        string path = ProofPath.Replace("claims-", "other-library-", StringComparison.Ordinal);
        CodeProofs proofs = CodeProofs.Open(path);
        ClaimResult asked = proofs.Check(new CodeClaim { Theorem = "Claims.guarded_throws", States = "", Fingerprint = "", About = [Method("Guarded")] });
        string[] parts = asked.Message.Split("\"\"\"");
        Assert.Contains("where", parts[1], StringComparison.Ordinal);
        ClaimResult result = proofs.Check(new CodeClaim { Theorem = "Claims.guarded_throws", States = parts[1], Fingerprint = parts[2].Split('"')[1], About = [Method("Guarded")] });
        Assert.Equal(ClaimStatus.CodeChanged, result.Status);
        Assert.Contains("another Dotnet.Outcome.bind", result.Message, StringComparison.Ordinal);
    }

    /// <summary>The second kernel answers from what other parts of Diesis hand to it, so its record is only for exactly these builds of all of them.</summary>
    [Fact]
    public void A_record_of_the_second_kernel_is_for_one_build_of_every_part()
    {
        SortedDictionary<string, Guid> builds = SecondOpinions.Builds();
        var parts = new HashSet<string>();
        var open = new Stack<Assembly>([typeof(SecondOpinions).Assembly, Assembly.Load("Diesis.Second")]);
        while (open.TryPop(out Assembly? part))
            if (parts.Add(part.GetName().Name!))
                foreach (AssemblyName other in part.GetReferencedAssemblies().Where(static o => o.Name!.StartsWith("diesis", StringComparison.OrdinalIgnoreCase))) open.Push(Assembly.Load(other));
        Assert.Equal(parts.Order(StringComparer.Ordinal), builds.Keys);
        string key = SecondOpinions.Key([1, 2, 3], builds);
        Assert.Equal(key, SecondOpinions.Key([1, 2, 3], SecondOpinions.Builds()));
        Assert.NotEqual(key, SecondOpinions.Key([1, 2, 4], builds));
        foreach (string part in builds.Keys) Assert.NotEqual(key, SecondOpinions.Key([1, 2, 3], new SortedDictionary<string, Guid>(builds, StringComparer.Ordinal) { [part] = Guid.Empty }));
    }

    // ---- whether the old test may go --------------------------------------------------------------

    private static readonly Lazy<MethodInfo> OldTests = new(static () => Assembly.LoadFrom(CompiledCodeSupport.OldTests(true)).GetType("Diesis.Samples.OldTests.Catalog", throwOnError: true)!.GetMethod("Of")!);

    internal static Action<string> Old(string name) => (Action<string>)OldTests.Value.Invoke(null, [name, (Func<int, int>)Math.Abs])!;

    private static ClaimResult Replace(string oldTest, Delegate[]? apart = null, Type[]? apartTypes = null)
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        return Proofs.Check(new CodeClaim
        {
            Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, About = [Method("Sign")], Otherwise = Old(oldTest), Apart = apart ?? [], ApartTypes = apartTypes ?? [],
        });
    }

    /// <summary>The methods are in the theorem. But the test ends before it has looked at anything, and passes whatever they give.</summary>
    [Theory]
    [InlineData("LaterThrownAway", "throws away the Task of Later.")]
    [InlineData("LaterThrownAwayAsValue", "throws away the Task of get_LaterAsValue.")]
    [InlineData("LaterThrownAwayWithNumber", "throws away the Task of LaterWithNumber.")]
    [InlineData("LaterThrownAwayOfAny", "throws away the Task of Run.")]
    [InlineData("LaterKept", "throws away the Task of LaterWithNumber.")]
    [InlineData("LaterOfDelegate", "throws away the Task of Invoke.")]
    [InlineData("LaterInVoid", "is async and gives back no Task.")]
    [InlineData("LaterConfigured", "throws away the Task of ConfigureAwait.")]
    [InlineData("LaterTwice", "throws away the Task of LaterWithNumber.")]
    [InlineData("LaterAndSilent", "calls Diesis.Samples.OldTests.OldTests.LaterAndSilent(), which is async and gives back no Task.")]
    public void An_old_test_that_nobody_waits_for_is_not_replaced_and_takes_no_place(string oldTest, string why)
    {
        ClaimResult result = Replace(oldTest);
        Assert.Equal(ClaimStatus.DoesNotReplace, result.Status);
        Assert.Contains($"Otherwise {why}", result.Message, StringComparison.Ordinal);
        // The code of this claim has changed, and the old test would have to answer for it.
        (string states, string print) = Agreed("Claims.midpoint_of_itself", "Midpoint");
        CodeClaim changed = new() { Theorem = "Claims.midpoint_of_itself", States = states, Fingerprint = print, About = [Method("Midpoint")], Otherwise = Old(oldTest) };
        Assert.Contains($"Otherwise {why}", Assert.Throws<CodeProofException>(() => Proofs.Verify(changed)).Message, StringComparison.Ordinal);
    }

    /// <summary>The variable behind it is only there for a value that nobody needs. And the methods of an array with two dimensions are written nowhere.</summary>
    [Theory]
    [InlineData("LaterWaited")]
    [InlineData("LaterInGrid")]
    public void An_old_test_that_hands_its_task_to_what_waits_is_replaced(string oldTest) => Assert.Equal(ClaimStatus.Proved, Replace(oldTest).Status);

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Only_a_task_that_is_thrown_away_is_not_waited_for(bool optimized)
    {
        using var library = CodeLibrary.Beside(CompiledCodeSupport.OldTests(optimized));
        CodeAssembly tests = library.Open(CompiledCodeSupport.OldTests(optimized));
        string[] found = [.. tests.Metadata.MethodDefinitions.Select(tests.Declared).Where(static m => m.TypeName.Contains("Catalog", StringComparison.Ordinal)).Select(NotWaitedFor.In).OfType<string>().Order(StringComparer.Ordinal)];
        Assert.Equal(["calls Diesis.Samples.OldTests.OldTests.LaterAndSilent(), which is async and gives back no Task", "is async and gives back no Task", "throws away the Task of ConfigureAwait", "throws away the Task of Invoke", "throws away the Task of Later",
            "throws away the Task of LaterWithNumber", "throws away the Task of LaterWithNumber", "throws away the Task of LaterWithNumber", "throws away the Task of Run", "throws away the Task of get_LaterAsValue"], found);
    }

    /// <summary>What the message lists, which has a line for each method that is left out.</summary>
    internal static string[] LeftOut(ClaimResult result)
    {
        Assert.Equal(ClaimStatus.DoesNotReplace, result.Status);
        Assert.Contains("does not replace the old test", result.Message, StringComparison.Ordinal);
        return [.. result.Message.Split('\n').Where(static l => l.StartsWith("  ", StringComparison.Ordinal)).Select(static l => l.Trim())];
    }

    [Theory]
    [InlineData("Sign")]
    [InlineData("SignThroughHelpers")]
    [InlineData("InLambda")]
    [InlineData("AsDelegate")]
    [InlineData("Later")]
    [InlineData("Iterated")]
    [InlineData("InLocalType")]
    [InlineData("InStaticConstructor")]
    [InlineData("InGenericType")]
    [InlineData("SignOfAnObject")]
    public void An_old_test_is_replaced_when_the_theorem_speaks_about_what_it_calls(string oldTest)
        => Assert.True(Replace(oldTest) is { Status: ClaimStatus.Proved }, Replace(oldTest).Message);

    private static ClaimResult ReplaceOverloads(string oldTest)
    {
        Type overloads = Sample("Overloads");
        (string states, string print) = Agreed("Claims.overloads_add", overloads);
        return Proofs.Check(new CodeClaim { Theorem = "Claims.overloads_add", States = states, Fingerprint = print, AboutTypes = [overloads], Otherwise = Old(oldTest) });
    }

    /// <summary>The theorem is about the methods for <c>int</c> and for one of two types named <c>Range</c>. Another method with the same name and as many parameters is another method.</summary>
    [Theory]
    [InlineData("OverloadsProved")]
    [InlineData("OverloadOfChar")]
    [InlineData("OverloadOfUint", "Diesis.Samples.Overloads.Of(uint)")]
    [InlineData("OverloadOfLong", "Diesis.Samples.Overloads.Of(long)")]
    [InlineData("OverloadOfOtherRange", "Diesis.Samples.Overloads.Of(Diesis.Samples.Range)")]
    public void Methods_of_one_name_are_told_apart_by_the_types_of_their_parameters(string oldTest, params string[] left)
    {
        ClaimResult result = ReplaceOverloads(oldTest);
        if (left.Length == 0) Assert.True(result.Status == ClaimStatus.Proved, result.Message);
        else Assert.Equal(left, LeftOut(result));
    }

    private static ClaimResult ReplaceBeside(string oldTest, bool byType)
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        return Proofs.Check(new CodeClaim
        {
            Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, Otherwise = Sample("Beside").GetMethod(oldTest)!.CreateDelegate<Action<string>>(),
            About = byType ? [] : [Method("Sign")], AboutTypes = byType ? [Sample("Integers")] : [],
        });
    }

    /// <summary>A theorem can speak about a condition that stands beside the old test. How the claim names it makes no difference.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_method_beside_the_old_test_counts_as_proved_when_the_theorem_names_it(bool byType)
    {
        Assert.True(ReplaceBeside("Sign", byType) is { Status: ClaimStatus.Proved }, ReplaceBeside("Sign", byType).Message);
        Assert.Equal(ClaimStatus.DoesNotReplace, ReplaceBeside("OnlyMidpoint", byType).Status);
    }

    private const string Shelf = "Diesis.Samples.Shelf", ForAType = "Diesis.Samples.ForATypeParameter";

    [Theory]
    [InlineData("SignAndMidpoint", "Diesis.Samples.Integers.Midpoint(int, int)")]
    // The object comes out of an array. Of such a one only the type counts, and .NET has had it, too.
    [InlineData("ThroughInterface", "Diesis.Samples.IShelf.Put(int)", "Diesis.Samples.IShelf.get_Free()", Shelf + ".CompareTo(Diesis.Samples.Shelf)", Shelf + ".Put(int)", Shelf + ".ToString()", Shelf + ".get_Free()", Shelf + ".new(int)", Shelf + ".set_Label(int)")]
    [InlineData("ThroughUnknownObject", "Diesis.Samples.IShelf.Put(int)", Shelf + ".Put(int)")]
    [InlineData("ThroughBaseType", Shelf + ".ToString()", Shelf + ".new(int)")]
    [InlineData("Fields", "Diesis.Samples.Counter.new()", "the field Diesis.Samples.Counter.Count", "the field Diesis.Samples.Shelf.Largest")]
    [InlineData("GenericCode", "Diesis.Samples.Drawer<int>.Add(int)", "Diesis.Samples.Drawer<int>.get_Count()", "Diesis.Samples.Drawer<int>.new()")]
    [InlineData("Reflected", "System.Reflection.MethodBase.Invoke(object, object[]), which can run any method of the project", "System.Type.GetMethod(string, System.Reflection.BindingFlags), which can run any method of the project",
        "an object that the test does not make, of the type System.Reflection.MethodInfo", "typeof(Diesis.Samples.Integers)")]
    [InlineData("WithObjectOfTheClass", "Diesis.Samples.Counter.Next()", "Diesis.Samples.Counter.new()")]
    // The test stands in the class above, and what is left out is called by the constructor of the class of the object.
    [InlineData("SignAfterMidpoint", "Diesis.Samples.Integers.Midpoint(int, int)")]
    // Static methods of an interface, called for a type parameter. What fills their place is not virtual.
    [InlineData("SignThroughATypeParameter", "Diesis.Samples.Integers.Midpoint(int, int)")]
    [InlineData("SignThroughAnInheritedMethod", "Diesis.Samples.Integers.Midpoint(int, int)")]
    [InlineData("SignThroughATypeOfTheProject", "Diesis.Samples.InterfaceCalls.MakesOne.Make(int)", "Diesis.Samples.InterfaceCalls.MakesStruct.Make(int)")]
    [InlineData("SignThroughAnInterfaceBelow", ForAType + ".Goes.Go(int)", ForAType + ".IGoesOn.Diesis.Samples.ForATypeParameter.IGoes.Go(int)")]
    [InlineData("SignThroughAnObjectWithAnInterfaceBelow", ForAType + ".Goes.Come(int)", ForAType + ".IGoes.Come(int)", ForAType + ".IGoesOn.Diesis.Samples.ForATypeParameter.IGoes.Come(int)")]
    // The compiler has written these methods. What they give, or call, is written by a person.
    [InlineData("SignAndAValueOfAType", ForAType + ".StartsInTheMiddle.get_First()")]
    [InlineData("SignAndEqualRecords", ForAType + ".Parity.Equals(Diesis.Samples.ForATypeParameter.Parity)", ForAType + ".Parity.new(int)")]
    [InlineData("SignAndTwoRecordsOfAType", ForAType + ".ParityOf<string>.Equals(Diesis.Samples.ForATypeParameter.ParityOf<string>)", ForAType + ".ParityOf<string>.new(string, int)")]
    [InlineData("SignAndAWrittenProperty", ForAType + ".Middle.set_Last(int)")]
    [InlineData("SignAndTwoRecords", ForAType + ".Parity.Equals(Diesis.Samples.ForATypeParameter.Parity)", ForAType + ".Parity.new(int)")]
    // It has written all of these. The theorem speaks about another type, and not about what became of the fields of this one.
    [InlineData("SignAndAPropertyOfAnotherType", "Diesis.Samples.Cell.get_Row()")]
    [InlineData("SignAndTwoValuesOfAnotherType", "Diesis.Samples.Cell.Equals(Diesis.Samples.Cell)")]
    // The test keeps an object of its own in a field. Another test has put one of the project there, and this one asks that first. Nobody looks which one it was.
    [InlineData("SignOfAKeptObject", "Diesis.Samples.Births.Gift.Cost()", "Diesis.Samples.Births.IItem.Cost()", "Diesis.Samples.Births.Price.Cost()", "Diesis.Samples.Births.Sale.Cost()")]
    public void A_method_that_the_old_test_calls_and_the_theorem_leaves_out_is_named(string oldTest, params string[] left)
        => Assert.Equal(left, LeftOut(Replace(oldTest)));

    /// <summary>A true theorem about an example says nothing about the code it was copied from.</summary>
    [Theory]
    [InlineData("Copied")]
    [InlineData("Nothing")]
    [InlineData("GivenDelegate")]
    public void An_old_test_that_calls_nothing_of_the_project_is_not_replaced(string oldTest)
        => Assert.Contains("calls no method of the project", Assert.Throws<CodeProofException>(() => Raise(Replace(oldTest))).Message, StringComparison.Ordinal);

    /// <summary>Reading the code cannot say what such a test runs, and then running it does.</summary>
    [Fact]
    public void An_old_test_that_finds_its_method_by_a_text_is_replaced_once_it_has_run()
    {
        ClaimResult read = Replace("SignByItsName");
        Assert.Equal(ClaimStatus.DoesNotReplace, read.Status);
        Assert.Contains("calls no method of the project. CheckByRunning runs the test once and sees what it calls.", read.Message, StringComparison.Ordinal);
        ClaimResult ran = WatchedTestTests.Run("SignByItsName");
        Assert.True(ran.Status == ClaimStatus.Proved, ran.Message);
    }

    private static void Raise(ClaimResult result) => throw new CodeProofException(result.Status == ClaimStatus.DoesNotReplace ? result.Message : "");

    [Fact]
    public void What_a_test_needs_only_for_its_input_can_be_named()
    {
        Assert.Equal(ClaimStatus.Proved, Replace("SignAndMidpoint", [Method("Midpoint")]).Status);
        // The test asks the interface, and nobody reads off the code that every object there is a shelf.
        Assert.Equal(["Diesis.Samples.IShelf.Put(int)", "Diesis.Samples.IShelf.get_Free()"], LeftOut(Replace("ThroughInterface", apartTypes: [Sample("Shelf")])));
        Assert.Equal(ClaimStatus.Proved, Replace("ThroughInterface", apartTypes: [Sample("Shelf"), Sample("IShelf")]).Status);
        Assert.Equal(ClaimStatus.Proved, Replace("GenericCode", apartTypes: [Sample("Drawer`1")]).Status);
        Assert.NotEmpty(LeftOut(Replace("SignAndMidpoint", [Method("Clamp")], [Sample("Shelf")])));
    }

    [Fact]
    public void A_claim_that_leaves_something_out_fails_and_does_not_run_the_old_test()
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        // Run, it would fail with another exception, since it is given no object.
        CodeProofException problem = Assert.Throws<CodeProofException>(() => Proofs.Verify(new CodeClaim
        {
            Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, About = [Method("Sign")], Otherwise = Old("ThroughUnknownObject"),
        }));
        Assert.Contains("Diesis.Samples.IShelf.Put(int)", problem.Message, StringComparison.Ordinal);
    }

    private static Delegate Either(Type of) => Method(Sample("Either").GetMethod("Of")!.MakeGenericMethod(of), null);

    internal static CodeClaim AboutEither(string? oldTest)
    {
        const string Theorem = "Claims.either_is_one_of_two";
        Delegate[] about = [Either(typeof(int))];
        (string states, string print) = Asked(ProofPath, new CodeClaim { Theorem = Theorem, States = "", Fingerprint = "", About = about });
        return new CodeClaim { Theorem = Theorem, States = states, Fingerprint = print, About = about, Otherwise = oldTest is null ? null : Old(oldTest) };
    }

    /// <summary>Each choice of type arguments is a method of its own, with a model and a name of its own.</summary>
    [Fact]
    public void A_claim_about_a_generic_method_is_about_its_type_arguments()
    {
        Assert.Equal(ClaimStatus.Proved, Proofs.Check(AboutEither(null)).Status);
        Assert.Equal(ClaimStatus.Proved, Proofs.Check(AboutEither("EitherOfInt")).Status);
        Assert.Equal(["Diesis.Samples.Either.Of<long>(bool, long, long)"], LeftOut(Proofs.Check(AboutEither("EitherOfLong"))));
        // What stands for the type parameter is only known to the caller of the helper.
        Assert.Equal(["Diesis.Samples.Either.Of<!!0>(bool, !!0, !!0)"], LeftOut(Proofs.Check(AboutEither("EitherThroughHelper"))));

        CodeClaim right = AboutEither(null);
        ClaimResult other = Proofs.Check(new CodeClaim { Theorem = right.Theorem, States = right.States, Fingerprint = right.Fingerprint, About = [Either(typeof(long))] });
        Assert.Contains("says nothing about Compiled.Diesis.Samples.Either.Of_of_long", other.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_claim_can_be_about_a_generic_type()
    {
        const string Theorem = "Claims.pop_of_empty_throws";
        Type stack = Sample("Stack`1").MakeGenericType(typeof(int));
        (string states, string print) = Agreed(Theorem, stack);
        CodeClaim Claim(params Type[] types) => new() { Theorem = Theorem, States = states, Fingerprint = print, AboutTypes = types, About = [Method(stack.GetMethod("Pop")!, Activator.CreateInstance(stack, 3))] };
        Assert.Equal(ClaimStatus.Proved, Proofs.Check(Claim(stack)).Status);
        Assert.Contains("says nothing about Compiled.Diesis.Samples.Stack_of_long", Proofs.Check(Claim(Sample("Stack`1").MakeGenericType(typeof(long)))).Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_method_of_dotnet_without_a_model_is_named()
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        ClaimResult result = Proofs.Check(new CodeClaim { Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, About = [(Func<int[]>)Array.Empty<int>] });
        Assert.Equal(ClaimStatus.CodeChanged, result.Status);
        Assert.Contains("a static field of a generic type", result.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Tests_that_ask_at_the_same_time_get_the_same_answers()
    {
        CodeClaim claim = Sign();
        var answers = new ClaimStatus[8];
        System.Threading.Tasks.Parallel.For(0, answers.Length, i => answers[i] = Proofs.Check(claim).Status);
        Assert.All(answers, static a => Assert.Equal(ClaimStatus.Proved, a));
    }

    // ---- the fingerprints of the library ----------------------------------------------------

    /// <summary>
    /// The table with which a proof file is compared is computed from Lean's own export of the library. With <c>DIESIS_LIBRARY_TABLE</c> set to its path, as
    /// <c>proving/scripts/compiled-code-library.sh</c> does, this test writes the table in place of comparing it.
    /// </summary>
    [Fact]
    public void The_table_has_what_each_version_of_Lean_makes_of_the_library()
    {
        string? write = Environment.GetEnvironmentVariable("DIESIS_LIBRARY_TABLE");
        var lines = new SortedSet<string>(StringComparer.Ordinal);
        var versions = new HashSet<string>();
        foreach (string path in Directory.GetFiles(Path.GetDirectoryName(ProofPath)!, "library-*.ndjson.gz"))
        {
            // A build accepts the exports of its own version, and that for 4.36.0 those of 4.35.0 too.
            string of = Path.GetFileName(path)["library-".Length..^".ndjson.gz".Length];
            if (of != LeanProfile.Version && !(of == "4.35.0" && LeanProfile.Version == "4.36.0")) continue;
            // With the fingerprints that a proof file is compared by, and so only of a file that the kernel accepts.
            CompiledCodeSupport.WithExport(path, export =>
            {
                ExportFile file = export.File;
                string version = file.Metadata.LeanVersion;
                versions.Add(version);
                var words = new KernelTerms(file.Exprs, file.Names);
                foreach (LeanTerm word in LeanSyntax.Vocabulary()) words.Of(word);
                foreach (string name in words.Constants.Union(file.Declarations.Select(d => LeanName.Format(file.Names, d.Name)).Where(static n => n.StartsWith("Dotnet.", StringComparison.Ordinal))))
                    lines.Add($"{version} {name} {(LeanName.TryParse(file.Names, name, out NameId id) ? export.FingerprintOf(id) : null)!.Value.ToHex()}");
            });
        }
        Assert.NotEmpty(versions);

        if (!string.IsNullOrEmpty(write))
        {
            foreach (string line in File.ReadAllLines(write).Where(l => l.Length > 0 && l[0] != '#' && !versions.Contains(l.Split(' ')[0]))) lines.Add(line);
            File.WriteAllText(write, "# Lean version, constant, fingerprint of its declaration. Written by proving/scripts/compiled-code-library.sh.\n" + string.Join('\n', lines) + "\n");
            return;
        }
        Assert.Contains(LeanProfile.Version, versions);
        foreach (string version in versions)
            Assert.Equal(lines.Where(l => l.StartsWith(version + " ", StringComparison.Ordinal)).Select(static l => l[(l.IndexOf(' ', StringComparison.Ordinal) + 1)..]),
                LibraryPins.For(version)!.Select(static p => $"{p.Key} {p.Value.ToHex()}").Order(StringComparer.Ordinal));
    }

    /// <summary>
    /// Tests ask in any order, and each question records only what it needs. A theorem counts by what it says. What its proof leads to may be recorded already or not, and that must not show.
    /// </summary>
    [Fact]
    public void Fingerprints_do_not_depend_on_what_was_asked_before()
    {
        string path = CompiledCodeSupport.LibraryExport;
        List<string> names = [];
        CompiledCodeSupport.WithExport(path, export => names = [.. export.File.Declarations.Select(d => LeanName.Format(export.File.Names, d.Name))]);
        string[] InOrder(IEnumerable<string> order)
        {
            string[] prints = [];
            CompiledCodeSupport.WithExport(path, export =>
                prints = [.. order.Select(name => $"{name} {(LeanName.TryParse(export.File.Names, name, out NameId id) ? export.FingerprintOf(id) : null)!.Value.ToHex()}").Order(StringComparer.Ordinal)]);
            return prints;
        }
        string[] inFileOrder = InOrder(names);
        Assert.Equal(inFileOrder, InOrder(Enumerable.Reverse(names)));
        Assert.Equal(inFileOrder, InOrder(names.OrderBy(static n => n, StringComparer.Ordinal)));
    }

    /// <summary>The script exports what this file names, so every word of a model has to be in it.</summary>
    [Fact]
    public void The_list_of_words_that_is_exported_is_complete()
    {
        var words = new KernelTerms(new ExprArena(new LevelArena()), new NameTable());
        foreach (LeanTerm word in LeanSyntax.Vocabulary()) words.Of(word);
        string[] named = [.. words.Constants.Order(StringComparer.Ordinal)];
        Assert.True(named.SequenceEqual(File.ReadAllLines(CompiledCodeSupport.Fixture("vocabulary.txt"))), "proving/fixtures/vocabulary.txt has to be:\n" + string.Join('\n', named));
    }

    [Fact]
    public void A_text_in_a_statement_is_written_as_in_the_code()
    {
        Assert.Equal("∀ (p : Compiled.Diesis.Samples.Payment), (Compiled.Diesis.Samples.Texts.InDollars p).returns (fun (r : Compiled.Diesis.Samples.Payment) => r.Currency = \"USD\")",
            string.Join(' ', Agreed("Claims.in_dollars_has_that_currency", Sample("Texts")).States.Split([' ', '\n'], StringSplitOptions.RemoveEmptyEntries)));
        Assert.Equal("Compiled.Diesis.Samples.Texts.Few null = Dotnet.Outcome.throws Dotnet.Exn.argument", Agreed("Claims.few_refuses_null", Sample("Texts")).States);

        var arena = new ExprArena(new LevelArena());
        var table = new NameTable();
        var terms = new KernelTerms(arena, table);
        var values = new ModelValues();
        foreach (string text in new[] { "", "eur", "a \"quoted\" \\ one", "\ud83d", "of more than thirty-two characters, and so in pieces" })
            Assert.Equal(CodeText.Of(text), new StatementText(arena, table, static _ => null).Of(terms.Of(LeanSyntax.OfKnown(values.Characters(text)))));
    }

    private static void WithChanged(Func<string, string> change, Action<string> then)
    {
        string path = Path.Combine(Path.GetTempPath(), $"diesis-{Guid.NewGuid():N}.ndjson");
        using (var reader = new StreamReader(new GZipStream(File.OpenRead(ProofPath), CompressionMode.Decompress), Encoding.UTF8))
        {
            string before = reader.ReadToEnd(), after = change(before);
            Assert.NotEqual(before, after);
            File.WriteAllText(path, after);
        }
        try
        {
            then(path);
        }
        finally
        {
            File.Delete(path);
        }
    }
}
