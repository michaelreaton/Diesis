// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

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
// seconds either way. Since the check on several threads, substitution's counters are per thread
// and the driver adds each thread's to its own; the checker's are per checker. The tests stay
// serial all the same: several redirect the process console and set environment variables.
[assembly: CollectionBehavior(DisableTestParallelization = true)]
