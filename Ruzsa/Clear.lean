module

public import Ruzsa.Bounds
public import Ruzsa.Raw
public import Ruzsa.Content
public import Ruzsa.Siegel

@[expose] public section

/-!
# A common integer denominator for the integral rows

Compare two integral representatives of the same binary sum of jets.
Independence gives an identity of polynomials, so content controls every
coefficient. The simultaneous clearer need only be chosen once, even though
the row coordinate index is infinite.
-/

noncomputable section
namespace Ruzsa.EulerData

open Polynomial Finset

variable {r : ℕ} (S : EulerData r)

private theorem binary_raw_rows (L : ℕ) (b : Fin (L+1) → Bool) :
    ((Polynomial.C (L.factorial : ℤ) * S.Q^L : ℤ[X]) : PowerSeries ℤ) *
      (∑ j, if b j then bop j.val S.g else 0) =
    ∑ i, ((∑ j, if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) * S.Y i := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ j, ∑ i, ((if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) *
        S.Y i := by
      apply Finset.sum_congr rfl
      intro j _
      cases hb : b j
      · simp
      · simpa using (S.raw_rows L j.val (Nat.le_of_lt_succ j.isLt))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul]
      exact congrArg (fun z : PowerSeries ℤ => z * S.Y i)
        (map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) _ _).symm

/-- Coefficients of a binary sum are cleared by the leading coefficient
of its individual denominator. -/
theorem dvd_sum_raw (L : ℕ) (b : Fin (L+1) → Bool) (V : ℤ[X])
    (P : Fin r → ℤ[X])
    (he : (V : PowerSeries ℤ) * (∑ j, if b j then bop j.val S.g else 0) =
        ∑ i, (P i : PowerSeries ℤ) * S.Y i)
    (i : Fin r) (n : ℕ) :
    (L.factorial : ℤ) ∣ V.leadingCoeff *
      (∑ j, if b j then (S.raw L j.val i).coeff n else 0) := by
  let A : Fin r → ℤ[X] := fun i => ∑ j, if b j then S.raw L j.val i else 0
  let D : ℤ[X] := Polynomial.C (L.factorial : ℤ) * S.Q^L
  have hraw : (D : PowerSeries ℤ) * (∑ j, if b j then bop j.val S.g else 0) =
      ∑ i, (A i : PowerSeries ℤ) * S.Y i := S.binary_raw_rows L b
  have hz : (∑ i, ((V * A i - D * P i : ℤ[X]) : PowerSeries ℤ) * S.Y i) = 0 := by
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hraw, ← he]
    ring
  have hpoly : V * A i = Polynomial.C (L.factorial : ℤ) * (S.Q^L * P i) := by
    rw [← mul_assoc]
    exact sub_eq_zero.mp (S.indep (fun k => V * A k - D * P k) hz i)
  have hcoeff : (A i).coeff n = ∑ j, if b j then (S.raw L j.val i).coeff n else 0 := by
    unfold A
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    cases hb : b j <;> simp
  rw [← hcoeff]
  exact leadingCoeff_dvd_of_cleared hpoly n

/-- The uniform integer multiplier for all raw polynomials and all their coefficients. -/
theorem common_dvd_raw (hs : S.SumBound) :
    ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L →
      ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((C : ℝ) * L) ∧
        ∀ j ≤ L, ∀ i n, (L.factorial : ℤ) ∣ (d : ℤ) * (S.raw L j i).coeff n := by
  obtain ⟨B, hB⟩ := hs
  refine ⟨2 * B, ?_⟩
  intro L hL
  let A : Fin (L+1) → Fin r × ℕ → ℤ :=
    fun j k => (S.raw L j.val k.1).coeff k.2
  have hbnd : 1 ≤ Real.exp ((B : ℝ) * L) := Real.one_le_exp (by positivity)
  obtain ⟨d, hd, hsize, hall⟩ := exists_common_clearer A L.factorial
    L.factorial_pos (Real.exp ((B : ℝ) * L)) hbnd (by
      intro b
      obtain ⟨V, P, hV, hv, heq⟩ := hB L hL b
      refine ⟨V.leadingCoeff.natAbs, Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hV), hv, ?_⟩
      intro k
      have ht := S.dvd_sum_raw L b V P heq k.1 k.2
      rw [Int.natCast_natAbs]
      rcases le_or_gt 0 V.leadingCoeff with h | h
      · rw [abs_of_nonneg h]
        exact ht
      · rw [abs_of_neg h, neg_mul]
        exact dvd_neg.mpr ht)
  refine ⟨d, hd, ?_, ?_⟩
  · convert hsize using 1
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  · intro j hj i n
    exact hall ⟨j, Nat.lt_succ_of_le hj⟩ (i,n)

end Ruzsa.EulerData

