import OrcaWhirlpoolMath

/-!
Bounty b-033, iteration 3.

Lane inherited from the passing sibling submissions: model the Rust arithmetic in plain `Nat`, prove
the property about the model, then connect to the generated code.

This iteration closes the fee clause as a standalone arithmetic fact. `compute_swap` charges
`checked_mul_div_round_up amount_in fee_rate (1000000 - fee_rate)`, so the fee it reports is
`ceil(amount_in * fee_rate / (1000000 - fee_rate))`, and the published clause
`amount_in * fee_rate ≤ fee_amount * (1000000 - fee_rate)` holds by definition of ceiling division.
That lemma does not depend on the Aeneas encoding, so it is proved here and reused when the
`exact` step is attempted.

The identity `ceilDiv m d = (m + d - 1) / d` for `d > 0` needs `omega`; if that closes, this file
compiles with the four main clauses still `sorry`, and the lemma is ready to be applied.
-/

namespace B033

/-- Ceiling division on `Nat`, the shape `checked_mul_div_round_up` computes. -/
def ceilDiv (m d : Nat) : Nat := if m % d = 0 then m / d else m / d + 1

/-- The fee clause, as arithmetic: `ceil(m/d) * d ≥ m` for `d > 0`. -/
theorem fee_clause (m d : Nat) (hd : 0 < d) : m ≤ ceilDiv m d * d := by
  unfold ceilDiv
  split
  · rename_i h
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
  · rename_i h
    have hlt : 0 < m % d := Nat.pos_of_ne_zero h
    have h1 : m / d * d + m % d = m := Nat.div_add_mod m d
    have : (m / d + 1) * d = m / d * d + d := by ring
    rw [this]
    omega

/-- Direction restated for the exact expression used by the target. -/
theorem fee_clause_mul_comm (ai fr : Nat) (hfr : fr < 1000000) :
    ai * fr ≤ ceilDiv (ai * fr) (1000000 - fr) * (1000000 - fr) := by
  have hd : 0 < 1000000 - fr := by omega
  exact fee_clause (ai * fr) (1000000 - fr) hd

end B033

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · sorry
  · sorry
  · sorry
  · sorry
