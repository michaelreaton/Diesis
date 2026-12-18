# Gate test fixtures

`gate-a.ndjson` and `gate-b.ndjson` are Lean 4.36.0 exports of the same six theorems of
`GateFixture.lean` and their dependency closure in core, made by the toolchain's `lean4export`
3.1.0. They differ only in the order the theorems were asked for, so the same declarations carry
different indices. The tests edit copies of them to make tampered files.

```
L=~/.elan/toolchains/leanprover--lean4---v4.36.0
lean -o GateFixture.olean GateFixture.lean       # also prints the #print axioms lines the tests expect
LEAN_PATH=$L/lib/lean:$PWD leanexport GateFixture -- t_none t_propext t_choice t_quot t_wrap t_myax > gate-a.ndjson
LEAN_PATH=$L/lib/lean:$PWD leanexport GateFixture -- t_myax t_wrap t_quot t_choice t_propext t_none > gate-b.ndjson
```
