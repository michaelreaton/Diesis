namespace Diesis;

/// <summary>The upstream kernel this assembly implements. Export metadata never selects a rule.</summary>
public static class LeanProfile
{
#if (LEAN_436_0 && (LEAN_437_0 || LEAN_437_1)) || (LEAN_437_0 && LEAN_437_1)
#error Conflicting Lean kernel profiles
#endif
#if LEAN_436_0
    public static string Version => "4.36.0";
    public static string GitHash => "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
#elif LEAN_437_0
    public static string Version => "4.37.0";
    public static string GitHash => "8ace68f13a4e75a6379035dc8cb6366221ca8c1d";
#elif LEAN_437_1
    public static string Version => "4.37.1";
    public static string GitHash => "6be762c4573d467cf3159beda61a8e74cc269a36";
#else
#error Missing Lean kernel profile
#endif

#if LEAN_437_0 || LEAN_437_1
    public static bool PartialStructureEta => true;
    internal static bool EarlyProofIrrelevance => true;
#else
    public static bool PartialStructureEta => false;
    internal static bool EarlyProofIrrelevance => false;
#endif
}
