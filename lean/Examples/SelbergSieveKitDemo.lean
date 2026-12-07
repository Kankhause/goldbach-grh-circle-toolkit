/-
Copyright (c) 2026 the goldbach-proofs-res
ources contributors. All rights reserved.
Rel
eased under Apache 2.0 license as described i
n the file LICENSE.

Worked examples for `Gol
dbachCircleToolkit.SelbergSieveKit`.
-/
impor
t GoldbachCircleToolkit.SelbergSieveKit

name
space GoldbachCircleToolkit

namespace Selber
gSieve

open Finset

/-! ## Example: the fund
amental lemma, in the shape it is stated -/


/-- The fundamental lemma with the modulus `1
`: every integer is coprime to `1`,
and the E
uler product over an empty set of primes is `
1`. -/
theorem selbergFundamentalLemmaModOneDemo (N : ℕ) :
    ((Finset.range
 (N + 1)).filter (fun n => Nat.Coprime n 1)).
card
      ≤ (N + 1) * (∏ p ∈ (1 : ℕ)
.primeFactors, (1 - (p : ℝ)⁻¹))
        
+ (1 : ℕ).divisors.card :=
  fundamental_le
mma N 1 squarefree_one

/-! ## Example: the p
air count is exact for two small moduli -/

/
-- The number of `u <= 12` with `2 ∣ u` and
 `3 ∣ (12 - u)` is `3`: the
solutions are `
0`, `6` and `12`. -/
theorem selbergPairCountTwelveDemo :
    ((Finset.r
ange 13).filter (fun u => 2 ∣ u ∧ 3 ∣ (
12 - u))).card = 3 := by
  decide

/-! ## Exa
mple: the two dimensional local factor for on
e prime -/

/-- For the single prime `5` the 
local factor of the pair sieve is `1 - 2/5`. 
-/
theorem selbergPairLocalFactorFiveDemo :
    ∑ d ∈ (5 : ℕ).divisors
, ∑ e ∈ (5 : ℕ).divisors,
        (if d
.Coprime e then
          ((ArithmeticFunctio
n.moebius d : ℝ) / (d : ℝ))
            *
 ((ArithmeticFunction.moebius e : ℝ) / (e :
 ℝ)) else 0)
      = (1 : ℝ) - 2 / 5 := b
y
  have h := sum_coprime_pairs_prod_primes {
(5 : ℕ)} (by
    intro p hp
    simp only [
Finset.mem_singleton] at hp
    subst hp
    
exact Nat.prime_five)
  simpa using h

end Se
lbergSieve

end GoldbachCircleToolkit


