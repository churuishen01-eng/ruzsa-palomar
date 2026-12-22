module

public import Ruzsa.Bounds
public import Ruzsa.Raw

@[expose] public section

/-!
# Removing the auxiliary factorial

Coefficientwise divisibility gives a quotient in ℤ[X]. Multiplying by
a nonzero constant leaves polynomial degrees unchanged, and the same
constant can be cancelled in the integral power series ring.
-/

noncomputable section
namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

/-- Divide the cleared raw rows by the single common factorial. -/
theorem rowBound_of_clear (h : S.Regular)
    (hc : ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ, 0 < d ∧
      (d : ℝ) ≤ Real.exp ((C : ℝ) * L) ∧
      ∀ j ≤ L, ∀ i n, (L.factorial : ℤ) ∣ (d : ℤ) * (S.raw L j i).coeff n) :
    S.RowBound := by
  obtain ⟨C, hc⟩ := hc
  refine ⟨C, ?_⟩
  intro L hL
  obtain ⟨d, hd, hb, hh⟩ := hc L hL
  have hw : ∀ (j : ℕ) (i : Fin r), ∃ W : ℤ[X], j ≤ L →
      Polynomial.C (d : ℤ) * S.raw L j i = Polynomial.C (L.factorial : ℤ) * W := by
    intro j i
    by_cases hj : j ≤ L
    · have hf : Polynomial.C (L.factorial : ℤ) ∣
          Polynomial.C (d : ℤ) * S.raw L j i := by
        rw [C_dvd_iff_dvd_coeff]
        intro n
        rw [coeff_C_mul]
        exact hh j hj i n
      obtain ⟨W,hW⟩ := hf
      exact ⟨W,fun _ => hW⟩
    · exact ⟨0,fun h' => (hj h').elim⟩
  choose W hW using hw
  refine ⟨d,hd,hb,W,?_,?_⟩
  · intro j hj
    have hf : (((Polynomial.C (L.factorial : ℤ) : ℤ[X]) : PowerSeries ℤ)) ≠ 0 := by
      simp [Nat.factorial_ne_zero]
    apply mul_left_cancel₀ hf
    calc
      _ = ((Polynomial.C (d : ℤ) : ℤ[X]) : PowerSeries ℤ) *
          (((Polynomial.C (L.factorial : ℤ) * S.Q^L : ℤ[X]) : PowerSeries ℤ) *
          bop j S.g) := by simp only [Polynomial.coe_mul]; ring
      _ = _ := by
        rw [S.raw_rows L j hj, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have he := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (hW j i hj)
        simp only [map_mul] at he
        rw [← mul_assoc, ← mul_assoc]
        exact congrArg (fun a : PowerSeries ℤ => a * S.Y i) he
  · intro j hj i
    have he := congrArg Polynomial.natDegree (hW j i hj)
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hf' : (L.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
    rw [natDegree_C_mul hd', natDegree_C_mul hf'] at he
    exact he ▸ S.raw_deg_regular h L j hj i

end Ruzsa.EulerData

