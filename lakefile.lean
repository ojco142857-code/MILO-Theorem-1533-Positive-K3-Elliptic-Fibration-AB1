import Lake
open Lake DSL

package «Teorema1533FibracionK3PositivaAB1» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib «Teorema1533FibracionK3PositivaAB1Verificado» where
  roots := #[`Teorema1533FibracionK3PositivaAB1, `Teorema1533FibracionK3PositivaAB1Verificado]
