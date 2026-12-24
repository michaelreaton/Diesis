// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Functions with free variables as arguments, checked against the function type that the applied
/// constant expects, and arguments whose own type is a dependent function type.
/// </summary>
public abstract class OpenFunctionArgumentTestsBase(ValueKernelClassGuard guard) : CompiledTelescopeExecutionTestsBase(guard)
{
    // Each level uses the function of the next one twice, so a check that did not share the work on
    // equal parts would take 2^60 steps. The innermost body names the variable outside all of them.
    [Theory]
    [InlineData(60, false)]
    [InlineData(60, true)]
    public void A_function_used_twice_at_each_level_is_checked_in_linear_time(int levels, bool dependent)
    {
        var f = NewFixture();
        ExprId family = f.Ax("family", f.Pi(f.D, f.Type));
        ExprId result = dependent ? f.App(family, f.V(0)) : f.D;
        ExprId function = f.Pi(f.D, result);
        ExprId both = f.Ax("both", f.Pi(function, f.Pi(function, f.D)));
        ExprId make = f.Ax("make", f.Pi(f.D, f.Pi(f.D, result)));
        ExprId wrong = f.Ax("wrong", f.Pi(f.D, f.Pi(f.D, f.E)));
        ExprId Nest(ExprId last)
        {
            ExprId term = f.V((uint)levels);
            for (int level = levels - 1; level >= 0; level--)
            {
                ExprId one = f.Lam(f.D, f.App(level == levels - 1 ? last : make, term, f.V(0)));
                term = f.App(both, one, one);
            }
            return f.Lam(f.D, term);
        }

        f.Accepts(f.Pi(f.D, f.D), Nest(make));
        f.Rejects(f.Pi(f.D, f.D), Nest(wrong));
        f.Accepts(f.Pi(f.D, f.D), Nest(make));
    }

    [Fact]
    public void A_function_that_passed_against_one_type_is_checked_again_against_another()
    {
        var f = NewFixture();
        ExprId pred = f.Ax("pred", f.Pi(f.Type, f.Pi(f.V(0), f.Type)));
        ExprId make = f.Ax("make", f.Pi(f.D, f.Pi(f.D, f.App(pred, f.D, f.V(0)))));
        // first (A : Type) (f : (x : A) -> pred A x) : D, and second wants the constant d1 in the result.
        ExprId first = f.Ax("first", f.Pi(f.Type, f.Pi(f.Pi(f.V(0), f.App(pred, f.V(1), f.V(0))), f.D)));
        ExprId second = f.Ax("second", f.Pi(f.Pi(f.D, f.App(pred, f.D, f.D1)), f.D));
        ExprId join = f.Ax("join", f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId same = f.Lam(f.D, f.App(make, f.V(1), f.V(0)));
        ExprId constant = f.Lam(f.D, f.App(make, f.V(1), f.D1));
        ExprId type = f.Pi(f.D, f.D);

        for (int round = 0; round < 4; round++)
        {
            f.Accepts(type, f.Lam(f.D, f.App(join, f.App(first, f.D, same), f.App(second, constant))));
            f.Rejects(type, f.Lam(f.D, f.App(join, f.App(first, f.D, same), f.App(second, same))));
            f.Rejects(type, f.Lam(f.D, f.App(join, f.App(second, constant), f.App(first, f.D, constant))));
            f.Rejects(type, f.Lam(f.D, f.App(first, f.E, same)));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(3)]
    [InlineData(40)]
    public void A_dependent_function_type_with_many_binders_is_compared_to_its_end(int binders)
    {
        var f = NewFixture();
        ExprId alias = f.Def("alias", f.Type, f.D);
        ExprId pred = f.Ax("pred", f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.V(1), f.Type))));
        // take (A : Type) (f : (x1 ... xn : A) -> pred A x1 xn) : D
        ExprId Function(Func<int, ExprId> domain, ExprId result, int first)
        {
            ExprId type = f.App(pred, result, f.V((uint)first), f.V(0));
            for (int k = binders - 1; k >= 0; k--) type = f.Pi(domain(k), type);
            return type;
        }
        ExprId expected = Function(k => f.V((uint)k), f.V((uint)binders), binders - 1);
        ExprId take = f.Ax("take", f.Pi(f.Type, f.Pi(expected, f.D)));
        ExprId good = f.Ax("good", Function(k => k % 2 == 0 ? alias : f.D, alias, binders - 1));
        // The last binder does not come back where the first one is asked for, or the domain is another one.
        ExprId last = f.Ax("last", binders > 1
            ? Function(_ => f.D, f.D, 0)
            : f.Pi(f.E, f.App(pred, f.E, f.V(0), f.V(0))));
        ExprId shorter = f.Ax("shorter", f.Pi(f.D, f.D));

        for (int round = 0; round < 4; round++)
        {
            f.Accepts(f.D, f.App(take, f.D, good));
            f.Rejects(f.D, f.App(take, f.D, last));
            f.Rejects(f.D, f.App(take, f.D, shorter));
            f.Rejects(f.D, f.App(take, f.E, good));
        }
    }
}

public sealed class OpenFunctionArgumentTests(ValueKernelClassGuard guard) : OpenFunctionArgumentTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class OpenFunctionArgumentTests_TermKernel(ValueKernelClassGuard guard) : OpenFunctionArgumentTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
