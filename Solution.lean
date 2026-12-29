/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle

/-!
# Solution module for `Challenge.lean`

Re-exports the `ConwayThrackle` library, which declares and proves all 14 comparison theorems of
`Challenge.lean` under the same names (`ConwayThrackle.Claims` and `ConwayThrackle.ClaimsGraphs`),
with the definitions of `Challenge.lean` declared verbatim. No `sorry`, no `native_decide`; the axioms
used are `propext`, `Classical.choice` and `Quot.sound`.
-/
