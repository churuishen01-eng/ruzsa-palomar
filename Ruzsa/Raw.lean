module

public import Ruzsa.System

@[expose] public section

/-!
# Integral representatives of the divided Euler derivatives

The numerator at level j has degree at most j M.  Clearing all the rows
at any fixed level L therefore requires no additional degree beyond L M.
-/

noncomputable section
namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

private theorem coeNatPoly (n : ℕ) :
    ((n : ℤ[X]) : PowerSeries ℤ) = (n : PowerSeries ℤ) :=
  map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) n

theorem P_identity (j : ℕ) :
    (j.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^j * bop j S.g =
      ∑ i, (S.P j i : PowerSeries ℤ) * S.Y i :=
  bop_system_identity S.hr S.Y S.Q S.C S.sys S.P S.P_zero S.P_succ j

/-- Rescaling to the same denominator simultaneously for all j ≤ L. -/
theorem raw_rows (L : ℕ) : S.Rows L L.factorial (S.raw L) := by
  intro j hj
  let d := L.factorial / j.factorial
  have hd : (L.factorial : PowerSeries ℤ) =
      (d : PowerSeries ℤ) * (j.factorial : PowerSeries ℤ) := by
    rw [← Nat.cast_mul, show d * j.factorial = L.factorial from
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)]
  have hp : (S.Q : PowerSeries ℤ)^L =
      (S.Q : PowerSeries ℤ)^(L-j) * (S.Q : PowerSeries ℤ)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have he : (L.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^L * bop j S.g =
      ((d : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^(L-j)) *
      ((j.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^j * bop j S.g) := by
    rw [hd,hp]
    ring
  simp only [raw, Polynomial.C_eq_natCast, Polynomial.coe_mul, coeNatPoly, Polynomial.coe_pow]
  rw [he, S.P_identity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [d]
  ring

/-- Uniqueness of every coefficient after clearing the two representations.
The power series proof does not divide by the auxiliary denominator. -/
theorem raw_single (j : ℕ) (V : ℤ[X]) (P : Fin r → ℤ[X])
    (he : (V : PowerSeries ℤ) * bop j S.g =
      ∑ i, (P i : PowerSeries ℤ) * S.Y i) :
    ∀ i, V * S.P j i = (j.factorial : ℤ[X]) * S.Q^j * P i := by
  let d : ℤ[X] := (j.factorial : ℤ[X]) * S.Q^j
  have hd : (d : PowerSeries ℤ) =
      (j.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^j := by
    simp only [d, Polynomial.coe_mul, coeNatPoly, Polynomial.coe_pow]
  have hz : (∑ i, ((V * S.P j i - d * P i : ℤ[X]) : PowerSeries ℤ) * S.Y i) = 0 := by
    have hsub (a b : ℤ[X]) :
        ((a - b : ℤ[X]) : PowerSeries ℤ) = (a : PowerSeries ℤ) - (b : PowerSeries ℤ) :=
      map_sub (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) a b
    simp only [hsub, Polynomial.coe_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [← S.P_identity, ← he, hd]
    ring
  intro i
  exact sub_eq_zero.mp
    (S.indep (fun k => V * S.P j k - d * P k) hz i)

private theorem thetaPoly_degree (p : ℤ[X]) :
    (X * derivative p).natDegree ≤ p.natDegree := by
  by_cases hp : p.natDegree = 0
  · simp [derivative_of_natDegree_zero hp]
  have h := natDegree_mul_le (p := (X : ℤ[X])) (q := derivative p)
  rw [natDegree_X] at h
  have := natDegree_derivative_lt hp
  omega

/-- Degree control is independent of the choice of the common denominator. -/
theorem P_deg (M : ℕ) (hq : S.Q.natDegree ≤ M)
    (hc : ∀ i j, (S.C i j).natDegree ≤ M) (j : ℕ) :
    ∀ i, (S.P j i).natDegree ≤ j*M := by
  induction j with
  | zero => intro i; rw [S.P_zero]; split <;> simp
  | succ j ih =>
    intro i
    rw [S.P_succ, Nat.succ_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [add_comm (j*M)]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact natDegree_mul_le_of_le hq ((thetaPoly_degree _).trans (ih i))
      · refine natDegree_mul_le_of_le ?_ (ih i)
        apply natDegree_mul_le.trans
        rw [natDegree_natCast,zero_add]
        exact (natDegree_add_le _ _).trans
          (max_le hq ((thetaPoly_degree _).trans hq))
    · exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
        natDegree_mul_le_of_le (ih k) (hc k i)

theorem raw_deg (M : ℕ) (hq : S.Q.natDegree ≤ M)
    (hc : ∀ i j, (S.C i j).natDegree ≤ M) (L : ℕ) :
    ∀ j ≤ L, ∀ i, (S.raw L j i).natDegree ≤ L*M := by
  intro j hj i
  unfold raw
  apply natDegree_mul_le.trans
  have hleft :
      (Polynomial.C ((L.factorial/j.factorial : ℕ) : ℤ) * S.Q ^ (L-j)).natDegree ≤
        (L-j)*M := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact natDegree_pow_le_of_le _ hq
  exact (Nat.add_le_add hleft (S.P_deg M hq hc j i)).trans
    (by rw [← Nat.add_mul, Nat.sub_add_cancel hj])

theorem raw_deg_regular (reg : S.Regular) (L : ℕ) :
    ∀ j ≤ L, ∀ i, (S.raw L j i).natDegree ≤ L*S.Q.natDegree :=
  S.raw_deg S.Q.natDegree le_rfl reg L

end Ruzsa.EulerData

