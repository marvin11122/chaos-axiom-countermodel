import Lake
open Lake DSL

package "chaos-axiom-countermodel" where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "master"

lean_lib ChaosAxiom where
  globs := #[.submodules `ChaosAxiom]
