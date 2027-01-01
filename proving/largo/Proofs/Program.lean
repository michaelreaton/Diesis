-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import CheckedFunctions
open Lean Meta
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
#eval show MetaM Unit from do
  let ops := mkApp (mkConst ``ConLeche.CheckerOps) (.const ``ConLeche.CheckM [.zero])
  Machine.Compile.translate #[(.lam `ops ops (mkConst ``Machine.check) .default, #[true, true, true]), (.lam `ops ops (mkConst ``Machine.readPins) .default, #[true]), (.lam `ops ops (mkConst ``Machine.checkStored) .default, #[true, true]),
    (.lam `ops ops (mkConst ``Machine.checkAnswered) .default, #[true, true, true, true, true]), (.lam `ops ops (mkConst ``Machine.readName) .default, #[true, true]),
    (.lam `ops ops (mkConst ``Machine.checkOpens) .default, #[true, true, true])] true
