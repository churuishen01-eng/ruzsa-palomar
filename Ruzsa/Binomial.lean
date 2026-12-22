module

public import Mathlib

@[expose] public section

/-!
# Integer-valued polynomials in the binomial basis

The Newton coefficients are obtained by solving a unit lower triangular
system over the integers.  Equality of the two polynomials then follows
from evaluation at the first d + 1 nonnegative integers.
-/

noncomputable section
open Polynomial Finset

namespace Ruzsa

/-- The polynomial X(X-1)⋯(X-k+1)/k! over ℚ. -/
def binomPoly (k : ℕ) : ℚ[X] := Ring.choose (X : ℚ[X]) k

theorem factorial_mul_choose_prod {S : Type*} [CommRing S] [BinomialRing S]
    (k : ℕ) (x : S) :
    (k.factorial : S) * Ring.choose x k = ∏ i ∈ range k, (x - i) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction k with
  | zero => simp [Polynomial.smeval_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, prod_range_succ]
    simp

theorem factorial_mul_binomPoly (k : ℕ) :
    (k.factorial : ℚ[X]) * binomPoly k = ∏ i ∈ range k, (X - (i : ℚ[X])) :=
  factorial_mul_choose_prod k (X : ℚ[X])

theorem binomPoly_aeval {S : Type*} [Ring S] [Algebra ℚ S] [BinomialRing S]
    (k : ℕ) (x : S) : aeval x (binomPoly k) = Ring.choose x k := by
  unfold binomPoly
  rw [Ring.map_choose, Polynomial.aeval_X]

theorem binomPoly_eval (k : ℕ) (x : ℚ) :
    (binomPoly k).eval x = Ring.choose x k := by
  change evalRingHom x (Ring.choose (X : ℚ[X]) k) = _
  rw [Ring.map_choose]
  simp

@[simp] theorem binomPoly_eval_int (k : ℕ) (l : ℤ) :
    (binomPoly k).eval (l : ℚ) = ((Ring.choose l k : ℤ) : ℚ) := by
  rw [binomPoly_eval]
  exact (Ring.map_choose (Int.castRingHom ℚ) l k).symm

@[simp] theorem binomPoly_eval_nat (k n : ℕ) :
    (binomPoly k).eval (n : ℚ) = (n.choose k : ℚ) := by
  rw [binomPoly_eval, Ring.choose_natCast]

theorem binomPoly_natDegree_le (k : ℕ) : (binomPoly k).natDegree ≤ k := by
  have h : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← Polynomial.natDegree_C_mul (p := binomPoly k) h, map_natCast,
    factorial_mul_binomPoly]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp only [← Polynomial.C_eq_natCast, Polynomial.natDegree_X_sub_C]
  simp

private theorem newtonValues (b : ℕ → ℤ) (m : ℕ) :
    ∃ c : ℕ → ℤ, ∀ n < m, b n = ∑ k ∈ range m, c k * (n.choose k : ℤ) := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    let a := b m - ∑ k ∈ range m, c k * (m.choose k : ℤ)
    let c' : ℕ → ℤ := fun k => if k = m then a else c k
    refine ⟨c', ?_⟩
    intro n hn
    have hsum : (∑ k ∈ range m, c' k * (n.choose k : ℤ)) =
        ∑ k ∈ range m, c k * (n.choose k : ℤ) := by
      refine sum_congr rfl ?_
      intro k hk
      simp [c', (mem_range.mp hk).ne]
    rw [sum_range_succ, hsum]
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with he | hl
    · subst n
      simp [c', a]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simpa only [Nat.cast_zero, mul_zero, add_zero] using hc n hl

/-- Only values at the first d + 1 nonnegative integers are needed. -/
theorem exists_newton_int_of_prefix (P : ℚ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (hv : ∀ n : ℕ, n ≤ d → ∃ z : ℤ, P.eval (n : ℚ) = (z : ℚ)) :
    ∃ c : ℕ → ℤ, P = ∑ k ∈ range (d+1), C (c k : ℚ) * binomPoly k := by
  have hv' (n : ℕ) : ∃ z : ℤ, n ≤ d → P.eval (n : ℚ) = (z : ℚ) := by
    by_cases h : n ≤ d
    · obtain ⟨z, hz⟩ := hv n h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hn => (h hn).elim⟩
  choose b hb using hv'
  obtain ⟨c, hc⟩ := newtonValues b (d+1)
  refine ⟨c, ?_⟩
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin (d+1) => (i.val : ℚ))
  · intro i j h
    exact Fin.ext (Nat.cast_injective (R := ℚ) h)
  · intro i
    rw [hb i.val (Nat.le_of_lt_succ i.isLt), hc i.val i.isLt, Polynomial.eval_finsetSum]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Polynomial.eval_mul,
      Polynomial.eval_C, binomPoly_eval_nat]
  · rw [Fintype.card_fin, Nat.lt_succ_iff, max_le_iff]
    refine ⟨hd, Polynomial.natDegree_sum_le_of_forall_le _ _ ?_⟩
    intro i hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((binomPoly_natDegree_le i).trans (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem exists_newton_int (P : ℚ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (hv : ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℚ) = (z : ℚ)) :
    ∃ c : ℕ → ℤ, P = ∑ k ∈ range (d+1), C (c k : ℚ) * binomPoly k :=
  exists_newton_int_of_prefix P d hd (fun n _ => hv n)

theorem binomPoly_mul_newton (p j : ℕ) :
    ∃ c : ℕ → ℤ,
      binomPoly p * binomPoly j = ∑ i ∈ range (p+j+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · exact Polynomial.natDegree_mul_le_of_le (binomPoly_natDegree_le p) (binomPoly_natDegree_le j)
  · intro n
    exact ⟨(n.choose p : ℤ) * n.choose j, by simp⟩

theorem binomPoly_pow_newton (p j : ℕ) :
    ∃ c : ℕ → ℤ,
      binomPoly p ^ j = ∑ i ∈ range (p*j+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · simpa only [Nat.mul_comm j p] using
      Polynomial.natDegree_pow_le_of_le j (binomPoly_natDegree_le p)
  · intro n
    exact ⟨(n.choose p : ℤ) ^ j, by simp⟩

theorem binomPoly_pow_mul_newton (p j k : ℕ) :
    ∃ c : ℕ → ℤ,
      binomPoly p ^ j * binomPoly k =
        ∑ i ∈ range (p*j+k+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · refine Polynomial.natDegree_mul_le_of_le ?_ (binomPoly_natDegree_le k)
    simpa only [Nat.mul_comm j p] using
      Polynomial.natDegree_pow_le_of_le j (binomPoly_natDegree_le p)
  · intro n
    exact ⟨(n.choose p : ℤ) ^ j * n.choose k, by simp⟩

theorem X_mul_binomPoly_pow_newton (p j : ℕ) :
    ∃ c : ℕ → ℤ,
      X * binomPoly p ^ j =
        ∑ i ∈ range (p*j+1+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · rw [Nat.add_comm (p*j) 1]
    refine Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_X_le ?_
    simpa only [Nat.mul_comm j p] using
      Polynomial.natDegree_pow_le_of_le j (binomPoly_natDegree_le p)
  · intro n
    exact ⟨(n : ℤ) * (n.choose p : ℤ) ^ j, by simp⟩

theorem binomPoly_affine_newton (u v j : ℕ) :
    ∃ c : ℕ → ℤ,
      (binomPoly j).comp (C (u : ℚ) + C (v : ℚ) * X) =
        ∑ i ∈ range (j+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · rw [Polynomial.natDegree_comp]
    have hlin : (C (u : ℚ) + C (v : ℚ) * X).natDegree ≤ 1 := by
      exact Polynomial.natDegree_add_le_of_degree_le
        (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    simpa only [Nat.mul_one] using Nat.mul_le_mul (binomPoly_natDegree_le j) hlin
  · intro n
    refine ⟨((u + v*n).choose j : ℤ), ?_⟩
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using
      binomPoly_eval_nat j (u + v*n)

end Ruzsa

