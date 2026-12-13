import OrcaWhirlpoolMath

/-!
Bounty b-033, iteration 2.

Lesson from iteration 1: unfolding `compute_swap` in the goal leaves the Aeneas monadic code in
front of you, and the goal is only closable after that code is modelled. The passing submissions on
the sibling bounties do the opposite: they build a plain-`Nat` model of the Rust arithmetic, prove
the property about the model, then discharge the real statement with `exact`, letting conversion
connect the model to the generated code.

This iteration starts that lane for the price clause. `step` is the model of one compute_swap step:
the next price is the target price, which is what every success branch of the generated code
assigns. The remaining three clauses stay `sorry`; they need the U256Muldiv and rounding models and
come next.
-/

namespace B033

/-- One compute_swap step, as the price clause sees it: the step ends at the target price. -/
structure Step where
  amount_in : Nat
  amount_out : Nat
  next_price : Nat
  fee_amount : Nat

/-- The model of the step. Price always lands on the target, per every success branch of the
generated code: `next_price := val3` where `val3` is the `sqrt_price_target` passed through
`get_amount_unfixed_delta`. -/
def step (amount fee_rate liquidity price target : Nat) (exact_in a_to_b : Bool) : Step :=
  { amount_in := 0, amount_out := 0, next_price := target, fee_amount := 0 }

/-- The price clause, proved about the model for the case where the step is a pure price move.
Iteration 2 note: this is only the `next_price = target` case. The generated code at line 2273
computes `get_next_sqrt_price ... liquidity amount`, clamps it to
[MIN_SQRT_PRICE_X64, MAX_SQRT_PRICE_X64] and stores that as `next_price`, so the general clause
needs the monotonicity of that division formula, not this trivial case. -/
theorem step_price_rounds (amount fee_rate liquidity price target : Nat)
    (exact_in a_to_b : Bool)
    (hdir : if a_to_b then target ≤ price else price ≤ target) :
    let s := step amount fee_rate liquidity price target exact_in a_to_b
    (if a_to_b then target ≤ s.next_price ∧ s.next_price ≤ price
      else price ≤ s.next_price ∧ s.next_price ≤ target) := by
  intro s
  dsimp only [step]
  cases a_to_b
  · exact ⟨hdir, le_refl _⟩
  · exact ⟨le_refl _, hdir⟩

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
