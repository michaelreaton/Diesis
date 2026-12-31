// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Second;

/// <summary>
/// Recognizes definitions that Lean ships, by a SHA-256 of the definition and everything it uses.
/// </summary>
/// <remarks>
/// Values of theorems and opaque constants do not count, only what they say. For another version of Lean add its
/// export to tests/fixtures/second/arithmetic.br. The test that reads it then says which lines are missing here.
/// </remarks>
internal static class Fingerprint
{
    private static readonly HashSet<string> Leans =
    [
        // 4.38.0-rc1
        "ByteArray.IsValidUTF8 aa554d71f2b7a20c275c329c077d94ee372017993795def4451157dcb3241dfe",
        // 4.38.0-rc1
        "ByteArray.getAsNat! 0283c88361393834d48e4a314e1dc006d1b9d5843713d2391e69849f5b85f94a",
        // 4.38.0-rc1
        "ByteArray.size b7bc7db919e314ac86ce159f8294ef5db5909f9039ad80100a4f88d4538cfe87",
        // 4.33.1, 4.34.0, 4.34.1
        "Nat.div c49a989b41baefe5601089c7d6a84cfd2964e515d39cd8ebb80e1e8baee53893",
        // 4.35.0, 4.36.0, 4.37.0, 4.37.1
        "Nat.div 5a926cfd1760ea501c44b87d17ef6146c0f093c234263457858c5ff0b4cb23ad",
        // 4.38.0-rc1
        "Nat.div e836d5efe40bd42be835eef9363dd9e9a15a231bae11d118150c8fa4063a5b0f",
        // 4.33.1, 4.34.0, 4.34.1
        "Nat.gcd a5252ffd5f24f920cf727b9197b4135e81754158a229c88ca6de17e045b056b9",
        // 4.35.0, 4.36.0
        "Nat.gcd dabfe732986bfe1a245cf4234f1ce465f0400083b803e87accc83ca474380ba9",
        // 4.37.0, 4.37.1
        "Nat.gcd 6eb1c47eddafbe6c0b3d3c2a2a3040ddbec8bc532a5d76f1df73a98c25a0661a",
        // 4.38.0-rc1
        "Nat.gcd 30dd175ff62bce72a63317ad716739e4cd140a8168ebf0756c13a77ed3f00216",
        // 4.33.1
        "Nat.land 70a0b00cf5757d7ccd527d97046960191af3104bc5cb7c6c279ee95c07161c55",
        // 4.34.0, 4.34.1
        "Nat.land b4a01758a7b86b0b24098ebdaac0d84394f7cd9e847cba965a5423e43e72534c",
        // 4.35.0, 4.36.0
        "Nat.land 687f9e240f7d87981c73dd82dcdcc9a35444bc843070c6b6ec402fcdd2a07186",
        // 4.37.0, 4.37.1
        "Nat.land b9975f6f962132f3c33c5756ba58489efdf46d01ed65fc9e38c6aeb182204772",
        // 4.38.0-rc1
        "Nat.land c0978d2a91b967ee588b01b0ad80edc2d28fc81e330bccaca20ef7c9f91fc5c8",
        // 4.33.1
        "Nat.lor 1c90a97e8597aeab02a460e8476bf3f394d0e1c9c86ab005732bed91f87951f8",
        // 4.34.0, 4.34.1
        "Nat.lor cb44bb87df40a73cf8f9c8702bcf5382b76e2e1e5d4543c76e99dc4d0504732b",
        // 4.35.0, 4.36.0
        "Nat.lor ebf1169326dee12c7688ce69e250b4ca56c3baae75a241dc2f4fa31a530c5e4d",
        // 4.37.0, 4.37.1
        "Nat.lor c1f8fa41647bad3341c4c585e5d498d647d551a530ed8350fb7a30df61470fd1",
        // 4.38.0-rc1
        "Nat.lor 99feb749d76cbb0052b33db1ff8edb18e73c780a2580ceba17f5aa59566c9fca",
        // 4.33.1, 4.34.0, 4.34.1
        "Nat.mod b7adc0af9ea43d42b32417ee8e7d8093e3ffb718bdad34b84efa3a2d0a8d171e",
        // 4.35.0, 4.36.0, 4.37.0, 4.37.1
        "Nat.mod b64adf2ac4cf5495e51593985186eb925f3dcedcda57ee220d90bd5cbedebdbb",
        // 4.38.0-rc1
        "Nat.mod 6d6de747dcf83fd0192d2ca6794c051e498795bcea7393321699acbfc419069a",
        // 4.33.1
        "Nat.xor 06610027d947ce68bc687abca8dc9e51cfdc8674f817e96a6aec81c51e4fe83f",
        // 4.34.0, 4.34.1
        "Nat.xor ea233a570554f5d271a390729226dd51e447d27d7751adffa8ccd2ea7ce46c26",
        // 4.35.0, 4.36.0
        "Nat.xor 6d2799d4aac53468c38614c1789d70a09bca5bae3d423155f18ee74d120cd0f0",
        // 4.37.0, 4.37.1
        "Nat.xor ddb1bbe34c88a636b51020bb6a2beed25b970c8f45c37aba9a4531b08437b78b",
        // 4.38.0-rc1
        "Nat.xor 0939f6006abbcdfe830c71e00b44a5b3f84701d574362e6398acbf48e6a17f16",
    ];

    public static bool IsLeans(Environment env, string name, Names names) =>
        env.Find(names.Of(name)) is not null && Leans.Contains(name + " " + Of(env, names.Of(name)));

    /// <summary>The hash of a constant with all it uses.</summary>
    public static string Of(Environment env, Name name)
    {
        using IncrementalHash hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        Dictionary<Expr, int> terms = [];
        HashSet<Name> seen = [name];
        Queue<Name> open = new([name]);
        while (open.TryDequeue(out Name? next))
        {
            Constant c = env.Get(next);
            Write("constant", Text(c.Name), c.GetType().Name);
            Array.ForEach(c.Params, p => Write("parameter", Text(p)));
            Write("type", Term(c.Type));
            switch (c)
            {
                case Definition { IsTheorem: false, IsOpaque: false } d:
                    Write("value", Term(d.Value));
                    break;
                case Inductive i:
                    Write("inductive", Number(i.NumParams));
                    Array.ForEach(i.All, Use);
                    Array.ForEach(i.Constructors, Use);
                    break;
                case Constructor k:
                    Use(k.Inductive);
                    break;
                case Recursor r:
                    Array.ForEach(r.All, Use);
                    break;
            }
        }

        return Convert.ToHexStringLower(hash.GetHashAndReset());

        void Write(params ReadOnlySpan<string> parts)
        {
            // Every part with its length, so that no two texts look alike.
            foreach (string part in parts)
            {
                hash.AppendData(Encoding.UTF8.GetBytes(Number(Encoding.UTF8.GetByteCount(part)) + ":" + part));
            }

            hash.AppendData("\n"u8);
        }

        void Use(Name used)
        {
            Write("uses", Text(used));
            if (seen.Add(used))
            {
                open.Enqueue(used);
            }
        }

        string Term(Expr e)
        {
            while (e.Kind == ExprKind.MData)
            {
                e = e.A;
            }

            if (terms.TryGetValue(e, out int number))
            {
                return Number(number);
            }

            string a = e.A is null ? "" : Term(e.A), b = e.B is null ? "" : Term(e.B), c = e.C is null ? "" : Term(e.C);
            Write(e.Kind.ToString(), Number(e.Index), a, b, c, e.Level?.ToString() ?? "", string.Join<Level>(' ', e.Levels),
                e.Data is byte[] bytes ? Convert.ToHexString(bytes) : Convert.ToString(e.Data, CultureInfo.InvariantCulture) ?? "");
            if (e.Name is not null)
            {
                Use(e.Name);
            }

            terms.Add(e, terms.Count);
            return Number(terms.Count - 1);
        }
    }

    private static string Number(int n) => n.ToString(CultureInfo.InvariantCulture);

    /// <summary>A name with the length of every part.</summary>
    private static string Text(Name n) => n.Prefix is null ? ""
        : Text(n.Prefix) + (n.Text is null ? "#" + n.Number.ToString(CultureInfo.InvariantCulture) : Number(n.Text.Length) + ":" + n.Text);
}
