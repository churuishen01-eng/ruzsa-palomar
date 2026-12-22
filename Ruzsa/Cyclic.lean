module

public import Ruzsa.Binomial

@[expose] public section

/-!
# Common denominators from the first row of a companion matrix

No integrality is required of the last row, nor do we introduce factorials
in passing from the cyclic row to the other rows.
-/

open Polynomial Finset

namespace Ruzsa

/-- Left multiplication by the first i transitions reads off row i. -/
theorem cyclic_pow_mul_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (z : Fin r) (hz : z.val = 0)
    (upper : ∀ i j : Fin r, i.val + 1 < r →
      A i j = if i.val + 1 = j.val then 1 else 0)
    (n : ℕ) (hn : n < r) (B : Matrix (Fin r) (Fin r) ℚ) (j : Fin r) :
    (A ^ n * B) z j = B ⟨n,hn⟩ j := by
  induction n generalizing B with
  | zero =>
    have hs : z = ⟨0,hn⟩ := Fin.ext hz
    rw [pow_zero, one_mul, hs]
  | succ n ih =>
    have hn' := Nat.lt_of_succ_lt hn
    rw [pow_succ, Matrix.mul_assoc, ih hn', Matrix.mul_apply]
    rw [sum_eq_single (⟨n+1,hn⟩ : Fin r)]
    · rw [upper _ _ hn, ite_eq_left rfl, one_mul]
    · intro a _ ha
      have ht : ¬ n+1 = a.val := fun he => ha (Fin.ext he.symm)
      rw [upper _ _ hn, ite_eq_right ht, zero_mul]
    · simp

/-- An integer-valued polynomial of degree at most d preserves a common
denominator for one matrix entry of the binomial polynomials up to d. -/
theorem binomPoly_entry_den {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (z j : Fin r) (m d : ℕ)
    (h : ∀ k ≤ d, ∃ a : ℤ, (m : ℚ) * (aeval A (binomPoly k)) z j = (a : ℚ))
    (P : ℚ[X]) (hd : P.natDegree ≤ d)
    (hv : ∀ n : ℕ, ∃ a : ℤ, P.eval (n : ℚ) = (a : ℚ)) :
    ∃ a : ℤ, (m : ℚ) * (aeval A P) z j = (a : ℚ) := by
  obtain ⟨c, hc⟩ := exists_newton_int P d hd hv
  have h' (k : ℕ) : ∃ a : ℤ, k ≤ d → (m : ℚ) * (aeval A (binomPoly k)) z j = (a : ℚ) := by
    by_cases hk : k ≤ d
    · obtain ⟨a, ha⟩ := h k hk
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hk' => (hk hk').elim⟩
  choose a ha using h'
  refine ⟨∑ k ∈ range (d+1), c k * a k, ?_⟩
  rw [hc, map_sum, Matrix.sum_apply, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
    Int.cast_mul, ← ha k (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

/-- A common denominator on the first row through L+r works on the whole
matrix through L. -/
theorem cyclic_binom_den {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (z : Fin r) (hz : z.val = 0)
    (upper : ∀ i j : Fin r, i.val + 1 < r →
      A i j = if i.val + 1 = j.val then 1 else 0)
    (m L : ℕ)
    (h : ∀ k ≤ L+r, ∀ j : Fin r, ∃ a : ℤ,
      (m : ℚ) * (aeval A (binomPoly k)) z j = (a : ℚ)) :
    ∀ k ≤ L, ∀ i j : Fin r, ∃ a : ℤ,
      (m : ℚ) * (aeval A (binomPoly k)) i j = (a : ℚ) := by
  intro k hk i j
  have hd : (X ^ i.val * binomPoly k).natDegree ≤ L+r := by
    apply le_trans (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow i.val).le
      (binomPoly_natDegree_le k))
    omega
  have hv : ∀ n : ℕ, ∃ a : ℤ, (X ^ i.val * binomPoly k).eval (n : ℚ) = (a : ℚ) := by
    intro n
    exact ⟨(n : ℤ) ^ i.val * (n.choose k : ℤ), by simp⟩
  obtain ⟨a, ha⟩ := binomPoly_entry_den A z j m (L+r) (fun t ht => h t ht j)
    (X ^ i.val * binomPoly k) hd hv
  rw [map_mul, Polynomial.aeval_X_pow, cyclic_pow_mul_entry A z hz upper i.val i.isLt] at ha
  exact ⟨a,ha⟩

end Ruzsa

