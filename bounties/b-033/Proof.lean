import OrcaWhirlpoolMath

/-!
Bounty b-033, iteration 1.

Goal for this pass: close the `next_price` clause only. Every success branch of `compute_swap`
assigns `next_price := sqrt_price_target`, so the clause follows from `hdir` once the monadic
case analysis is unpacked. The three arithmetic clauses stay `sorry`; this iteration measures how
the goal state decomposes after the do-block is unfolded, which is what the later iterations build on.
-/

set_option maxHeartbeats 1000000 in
theorem orca_whirlpool_math.math.swap_math.compute_swap_rounds_for_pool
    (amount : Aeneas.Std.U64) (fee_rate : Aeneas.Std.U16)
    (liquidity price target : Aeneas.Std.U128) (exact_in a_to_b : Bool)
    (s : orca_whirlpool_math.math.swap_math.SwapStepComputation)
    (hprice : 4295048016 ≤ price.val ∧ price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧ target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (h : orca_whirlpool_math.math.swap_math.compute_swap amount fee_rate liquidity price target
      exact_in a_to_b = Aeneas.Std.Result.ok (.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧ s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧ s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liquidity.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liquidity.val * (hi - lo)
    else
      liquidity.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liquidity.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
     else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤ s.fee_amount.val * (1000000 - fee_rate.val) := by
  have hnp : s.next_price = sqrt_price_target := by
    unfold orca_whirlpool_math.math.swap_math.compute_swap at h
    simp only [] at h
    repeat (first
      | split at h
      | (simp only [Aeneas.Std.Result.ok.injEq, core.result.Result.Ok.injEq] at h;
         subst h; rfl)
      | simp at h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnp]
    split <;> omega
  · sorry
  · sorry
  · sorry
