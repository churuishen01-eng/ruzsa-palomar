module

public import Ruzsa.System
public import Ruzsa.Vandermonde
public import Ruzsa.Cyclic

@[expose] public section

/-!
# Splitting the matrix at infinity

A denominator bound on the cyclic row suffices: the fixed shift in the
length and the power of the leading coefficient both cost at most an
exponential factor.
-/

open Polynomial

namespace Ruzsa.EulerData

variable {r : ℕ} (S : EulerData r)

theorem upperA (i j : Fin r) (hi : i.val + 1 < r) :
    S.A i j = if i.val + 1 = j.val then 1 else 0 := by
  rw [A, Matrix.of_apply, S.upper i j hi]
  split
  · rw [coeff_natDegree, div_self]
    exact_mod_cast leadingCoeff_ne_zero.mpr S.hQ
  · simp

private theorem clear_abs_pow (d k : ℕ) (c : ℤ) (b : ℚ)
    (h : ∃ a : ℤ, ((d : ℚ) * (c : ℚ)^k) * b = (a : ℚ)) :
    ∃ a : ℤ, ((d * c.natAbs ^ k : ℕ) : ℚ) * b = (a : ℚ) := by
  obtain ⟨a, ha⟩ := h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, ← abs_pow]
  rcases le_total 0 ((c:ℚ)^k) with hp | hp
  · exact ⟨a, by rw [abs_of_nonneg hp, ha]⟩
  · exact ⟨-a, by rw [abs_of_nonpos hp, mul_neg, neg_mul, ha, Int.cast_neg]⟩

private theorem growth_shift (d L C B r : ℕ) (hL : 1 ≤ L)
    (h : (d : ℝ) ≤ Real.exp ((C : ℝ) * ((L+r : ℕ) : ℝ))) :
    ((d * B ^ (L+r) : ℕ) : ℝ) ≤
      Real.exp ((((C:ℝ) + B) * (1 + r)) * L) := by
  have hB : (B:ℝ) ≤ Real.exp (B:ℝ) := by linarith [Real.add_one_le_exp B]
  have hshift : ((L+r:ℕ) : ℝ) ≤ (1+(r:ℝ))*L := by
    exact_mod_cast (show L+r ≤ (1+r)*L by nlinarith)
  rw [Nat.cast_mul, Nat.cast_pow]
  refine (mul_le_mul h (pow_le_pow_left₀ (Nat.cast_nonneg _) hB (L+r))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ = ((C : ℝ)+B)*((L+r:ℕ):ℝ) := by ring
    _ ≤ ((C:ℝ)+B)*((1+(r:ℝ))*L) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = _ := by ring

/-- The companion matrix at infinity has a rational linear-factor annihilator. -/
theorem split_of_first_row
    (h : ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ, 0 < d ∧
      (d : ℝ) ≤ Real.exp ((C:ℝ) * L) ∧ ∀ k ≤ L, ∀ j, ∃ a : ℤ,
      ((d:ℚ) * (S.Q.leadingCoeff:ℚ)^L) *
        (Polynomial.aeval S.A (binomPoly k)) S.z j = (a:ℚ)) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ,
      Polynomial.aeval S.A (∏ i, (Polynomial.X - Polynomial.C (α i))) = 0 := by
  obtain ⟨C,h⟩ := h
  let B := S.Q.leadingCoeff.natAbs
  have hB : 0 < B := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr S.hQ)
  apply matrix_vandermonde_annihilator S.A (((C:ℝ)+B)*(1+r))
  intro L hL
  obtain ⟨d, hd, hb, hints⟩ := h (L+r) (by omega)
  refine ⟨d * B^(L+r), by positivity, growth_shift d L C B r hL hb, ?_⟩
  apply cyclic_binom_den S.A S.z rfl S.upperA
  intro k hk j
  exact clear_abs_pow d (L+r) S.Q.leadingCoeff _ (hints k hk j)

end Ruzsa.EulerData

