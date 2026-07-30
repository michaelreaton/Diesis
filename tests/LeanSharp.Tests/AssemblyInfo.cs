using Xunit;

// The kernel's instrumentation counters — `Subst.TraverseSteps` and the checker's call counts —
// are static, because they measure the process rather than any one object. Tests that measure
// work read them as a delta across an operation, and xUnit runs test classes in parallel by
// default, so any other class doing kernel work inside that window is added to the delta.
//
// This is not hypothetical and it is not a hang: `No_single_calibration_case_dominates_the_measured_work`
// failed once and then passed on an identical rerun, which is the worst way for a test to be
// wrong. A test that fails one run in ten reports coverage it does not have, and the failure
// gets attributed to whatever was being changed at the time.
//
// Serialising the assembly is the honest fix, and it is cheap here — the suite is a couple of
// seconds either way. Making the counters thread-local instead would be wrong: they are meant to
// total the process's work, and the checker itself is single-threaded per declaration.
[assembly: CollectionBehavior(DisableTestParallelization = true)]
