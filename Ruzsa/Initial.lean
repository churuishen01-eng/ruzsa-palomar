module

public import Ruzsa.System
public import Ruzsa.Binomial
public import Ruzsa.Columns

@[expose] public section

/-!
# Initial rows of a cyclic Euler system

The first r binomial derivatives span the r ordinary Euler iterates over ℤ.
The same change of basis reads back the common polynomial denominator.
-/

noncomputable section

namespace Ruzsa.EulerData

open Polynomial Finset

variable {r : ℕ} (S : EulerData r)

/-- A single bound works for every member of the fixed companion system. -/
theorem uniform_short : ∃ B : ℕ, ∀ R ≥ B, ∀ i, ShortJet S.g R (S.Y i) := by
  choose N hN using fun i : Fin r => theta_short S.g i.val
  refine ⟨∑ i, N i, ?_⟩
  intro R hR i
  rw [S.cyclic i]
  exact hN i R ((single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hR)

private theorem initial_expansion (i : Fin r) :
    ∃ b : Fin r → ℤ, S.Y i = ∑ j, (b j : PowerSeries ℤ) * bop j.val S.g := by
  obtain ⟨b, hb⟩ := exists_newton_int ((X : ℚ[X]) ^ i.val) (r-1)
    (by rw [natDegree_X_pow]; omega) (fun n => ⟨(n : ℤ)^i.val, by simp⟩)
  rw [Nat.sub_add_cancel S.hr] at hb
  have he (n : ℕ) : (n : ℤ)^i.val = ∑ j : Fin r, b j.val * (n.choose j.val : ℤ) := by
    have h := congrArg (Polynomial.eval (n : ℚ)) hb
    rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at h
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, binomPoly_eval_nat] at h
    exact_mod_cast h
  have hθ (k n : ℕ) :
      PowerSeries.coeff n (theta^[k] S.g) = (n : ℤ)^k * PowerSeries.coeff n S.g := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', coeff_theta, ih, pow_succ', mul_assoc]
  refine ⟨fun j => b j.val, ?_⟩
  rw [S.cyclic i]
  change theta^[i.val] S.g = _
  ext n
  rw [hθ, he, sum_mul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_intCast_mul, Int.cast_id, coeff_bop, mul_assoc]

/-- The common denominator times a standard row lies in the integer
polynomial span of the first r numerator rows. -/
theorem rows_initial {L d : ℕ} {W : ℕ → Fin r → ℤ[X]}
    (hrows : S.Rows L d W) (hr : r ≤ L) :
    ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then Polynomial.C (d : ℤ) * S.Q ^ L else 0) =
        ∑ j : Fin r, c j * W j.val l := by
  classical
  intro i
  obtain ⟨b,hb⟩ := S.initial_expansion i
  let c : Fin r → ℤ[X] := fun j => Polynomial.C (b j)
  let D : ℤ[X] := Polynomial.C (d : ℤ) * S.Q ^ L
  have hsum : (D : PowerSeries ℤ) * S.Y i =
      ∑ l, ((∑ j : Fin r, c j * W j.val l : ℤ[X]) : PowerSeries ℤ) * S.Y l := by
    rw [hb, mul_sum]
    have hcast (l : Fin r) :
        ((∑ j : Fin r, c j * W j.val l : ℤ[X]) : PowerSeries ℤ) =
          ∑ j, (b j : PowerSeries ℤ) * (W j.val l : PowerSeries ℤ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      have hc (x : ℤ) : PowerSeries.C x = (x : PowerSeries ℤ) := by
        simpa only [Int.cast_id] using map_intCast (PowerSeries.C (R := ℤ)) x
      simp only [c, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_mul, Polynomial.coe_C, hc]
    simp only [hcast, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm]
    change (b j : PowerSeries ℤ) *
        (((Polynomial.C (d : ℤ) * S.Q ^ L : ℤ[X]) : PowerSeries ℤ) * bop j.val S.g) = _
    rw [hrows j.val (j.isLt.le.trans hr), mul_sum]
    simp only [mul_assoc]
  let P : Fin r → ℤ[X] := fun l =>
    (if i = l then D else 0) - ∑ j : Fin r, c j * W j.val l
  have hP : ∀ l, P l = 0 := by
    apply S.indep
    simp only [P, Polynomial.coe_sub, sub_mul, sum_sub_distrib]
    rw [← hsum, sub_eq_zero]
    rw [sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  exact ⟨c, fun l => sub_eq_zero.mp (hP l)⟩

end Ruzsa.EulerData

