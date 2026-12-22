module

public import Mathlib

@[expose] public section

/-!
Determinant estimate for rows sampled with minimal total index.
The prime congruence is imposed coordinate by coordinate.  Multilinearity
avoids any need to choose a basis in positive characteristic.
-/

namespace Ruzsa
namespace RankDet

open Finset Matrix

variable {d : ℕ}

/-- The square matrix obtained by sampling the row function at the indices in n. -/
def sample (v : ℕ → Fin d → ℤ) (n : Fin d → ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of (fun i => v (n i))

/-- A minor is minimal if moving some rows earlier without moving any row
later forces a zero determinant. -/
def Minimal (v : ℕ → Fin d → ℤ) (n : Fin d → ℕ) : Prop :=
  ∀ m : Fin d → ℕ, (∀ i, m i ≤ n i) → (∑ i, m i) < (∑ i, n i) →
    (sample v m).det = 0

lemma injective_indices {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hne : (sample v n).det ≠ 0) : Function.Injective n := by
  intro i j hij
  by_contra h
  exact hne (Matrix.det_zero_of_row_eq h (by funext k; simp [sample, hij]))

/-- Subtracting the row p places earlier, everywhere that such a row
exists, preserves the determinant. -/
lemma subtract_rows {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hmin : Minimal v n) (p : ℕ) (hp : 0 < p) :
    (Matrix.of (fun i => v (n i) +
      (if p ≤ n i then -v (n i - p) else 0))).det = (sample v n).det := by
  classical
  let a (i : Fin d) := v (n i)
  let b (i : Fin d) := if p ≤ n i then -v (n i - p) else 0
  change Matrix.detRowAlternating (a + b) = Matrix.detRowAlternating a
  rw [AlternatingMap.map_add_univ]
  rw [Fintype.sum_eq_single (univ : Finset (Fin d))]
  · simp
  intro s hs
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs)
  let m (j : Fin d) := if j ∈ s then n j else n j - p
  let u (j : Fin d) : ℤ := if j ∈ s then 1 else if p ≤ n j then -1 else 0
  have he : s.piecewise a b = fun j => u j • v (m j) := by
    funext j
    by_cases hj : j ∈ s
    · simp [a, u, m, hj]
    · by_cases hjp : p ≤ n j <;> simp [b, u, m, hj, hjp]
  rw [he, AlternatingMap.map_smul_univ]
  by_cases hip : p ≤ n i
  · have hlt : (∑ j, m j) < (∑ j, n j) := by
      apply Finset.sum_lt_sum
      · intro j _
        simp only [m]
        split <;> omega
      · exact ⟨i, mem_univ _, by simp only [m, ite_eq_right hi]; omega⟩
    have hz := hmin m (by intro j; simp only [m]; split <;> omega) hlt
    change _ • (sample v m).det = _
    rw [hz, smul_zero]
  · have hz : (∏ j, u j) = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [u,hi,hip])
    rw [hz, zero_smul]

lemma prime_dvd_det {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hmin : Minimal v n) (p : ℕ) (hp : 0 < p)
    (hperiod : ∀ i j, (p : ℤ) ∣ v (i + p) j - v i j) :
    (∏ i, if p ≤ n i then (p : ℤ) else 1) ∣ (sample v n).det := by
  let e (i : Fin d) : ℤ := if p ≤ n i then p else 1
  let a : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of (fun i => v (n i) + (if p ≤ n i then -v (n i - p) else 0))
  have hv (i j : Fin d) : e i ∣ a i j := by
    by_cases h : p ≤ n i
    · simpa [e, a, h, Nat.sub_add_cancel h, sub_eq_add_neg] using hperiod (n i - p) j
    · simp [e, h]
  choose b hb using hv
  have hmat : a = Matrix.of (fun i j => e i * (Matrix.of b) i j) := by
    ext i j
    exact hb i j
  change (∏ i, e i) ∣ _
  rw [← subtract_rows hmin p hp]
  change _ ∣ a.det
  rw [hmat, Matrix.det_mul_column]
  exact dvd_mul_right _ _

/-- Every prime contributes one factor for each row whose index reaches it. -/
theorem primorial_dvd_det {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ} {R : ℕ}
    (hmin : Minimal v n)
    (hperiod : ∀ p : ℕ, p.Prime → R < p → ∀ i j, (p : ℤ) ∣ v (i + p) j - v i j) :
    (∏ i, ∏ p ∈ (range (n i + 1)).filter (fun p => p.Prime ∧ R < p), (p : ℤ)) ∣
      (sample v n).det := by
  let S := (range ((∑ i, n i) + 1)).filter (fun p => p.Prime ∧ R < p)
  have he (i : Fin d) :
      (∏ p ∈ (range (n i + 1)).filter (fun p => p.Prime ∧ R < p), (p : ℤ)) =
      ∏ p ∈ S, if p ≤ n i then (p : ℤ) else 1 := by
    rw [← Finset.prod_filter]
    have hle : n i ≤ ∑ j, n j :=
      Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)
    congr 1
    ext p
    simp only [S, mem_filter, mem_range]
    constructor
    · rintro ⟨hp,hpr⟩
      exact ⟨⟨by omega,hpr⟩,by omega⟩
    · rintro ⟨⟨-, hpr⟩, hp⟩
      exact ⟨by omega, hpr⟩
  simp_rw [he]
  rw [Finset.prod_comm]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    have hp' := (mem_filter.mp hp).2.1
    have hq' := (mem_filter.mp hq).2.1
    have hpc := (Nat.coprime_primes hp' hq').mpr hpq
    change IsCoprime (∏ i, if p ≤ n i then (p : ℤ) else 1)
      (∏ i, if q ≤ n i then (q : ℤ) else 1)
    refine IsCoprime.prod_left (fun i _ => IsCoprime.prod_right (fun j _ => ?_))
    split
    · split
      · exact hpc.isCoprime
      · exact isCoprime_one_right
    · exact isCoprime_one_left
  · intro p hp
    obtain ⟨hpr, hR⟩ := (mem_filter.mp hp).2
    exact prime_dvd_det hmin p hpr.pos (hperiod p hpr hR)


/-- Leibniz estimate with a separate upper bound for each row. -/
lemma det_abs_le (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (hu : ∀ i j, |A i j| ≤ u i) :
    |A.det| ≤ (d.factorial : ℝ) * ∏ i, u i := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  change abv A.det ≤ _
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin d), abv (Equiv.Perm.sign σ • ∏ i, A (σ i) i) :=
            abv.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ∏ i, u i := by
      refine Finset.sum_le_sum ?_
      intro σ _
      rw [abv.map_units_int_smul, abv.map_prod, ← Equiv.prod_comp σ u]
      exact Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun i _ => hu (σ i) i)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- The numerical condition passed to the prime estimate. -/
theorem det_estimate {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ} {R : ℕ}
    (hmin : Minimal v n) (hne : (sample v n).det ≠ 0)
    (hperiod : ∀ p : ℕ, p.Prime → R < p → ∀ i j, (p : ℤ) ∣ v (i + p) j - v i j)
    (u : Fin d → ℝ) (hu : ∀ i j, |(v (n i) j : ℝ)| ≤ u i) :
    (∏ i, ∏ p ∈ (range (n i + 1)).filter (fun p => p.Prime ∧ R < p), (p : ℝ)) ≤
      (d.factorial : ℝ) * ∏ i, u i := by
  have hdvd := primorial_dvd_det hmin hperiod
  have hlo := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
  have hlo' := (Int.cast_le (R := ℝ)).mpr hlo
  rw [Int.cast_abs] at hlo'
  simp only [Int.cast_prod, Int.cast_natCast] at hlo'
  apply hlo'.trans
  rw [show ((sample v n).det : ℝ) = _ from
    (Int.castRingHom ℝ).map_det (sample v n)]
  exact det_abs_le _ u hu

end RankDet
end Ruzsa

