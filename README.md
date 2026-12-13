# b033-ci

Compile-only runner for the Lean Directory proof bounty b-033
(`orca_whirlpool_math.math.swap_math.compute_swap_rounds_for_pool`).

The proof work happens in `bounties/b-033/Proof.lean`. The workflow clones the target
repository at the pinned commit `ec085d86e5`, builds
`docs/case-studies/orca-whirlpools/lean`, then elaborates the proof against it and prints
the axiom list. This exists because the machine used to write the proof cannot hold the
Mathlib build.

Nothing here is submitted upstream until the proof passes and the solver's own checks agree.
