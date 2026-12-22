module

public import Ruzsa.System

@[expose] public section

/-!
# The Euler operator on the fibre at infinity

The leading coefficients coming from differentiating the numerator and the
denominator cancel. Only multiplication by the limiting matrix remains.
-/

noncomputable section
namespace Ruzsa.EulerData
open Polynomial Finset

private lemma top_coeff_X_deriv (P : ℤ[X]) (d : ℕ) :
    (X * derivative P).coeff d = P.coeff d * d := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private lemma top_deg_X_deriv {P : ℤ[X]} {d : ℕ} (h : P.natDegree ≤ d) :
    (X * derivative P).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [top_coeff_X_deriv, coeff_eq_zero_of_natDegree_lt (h.trans_lt hn), zero_mul]

private lemma top_coe_sum {r : ℕ} (P : Fin r → ℤ[X]) :
    ((∑ i, P i : ℤ[X]) : PowerSeries ℤ) = ∑ i, (P i : PowerSeries ℤ) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) P Finset.univ

variable {r p : ℕ} (S : EulerData r)

private def thetaNum (q : ℤ[X]) (P : Fin r → ℤ[X]) (i : Fin r) : ℤ[X] :=
  q * ((X * derivative (P i)) * S.Q + ∑ j, P j * S.C j i) -
    P i * ((X * derivative q) * S.Q)

private lemma thetaNum_data (hr : S.Regular) {q : ℤ[X]} (hn : q ≠ 0)
    {P : Fin r → ℤ[X]} (hP : ∀ i, (P i).natDegree ≤ q.natDegree) (i : Fin r) :
    (S.thetaNum q P i).natDegree ≤ (q * (q * S.Q)).natDegree ∧
      (S.thetaNum q P i).coeff (q * (q * S.Q)).natDegree =
        q.leadingCoeff * ∑ j, (P j).coeff q.natDegree * (S.C j i).coeff S.Q.natDegree := by
  have hsum : (∑ j, P j * S.C j i).natDegree ≤ q.natDegree + S.Q.natDegree := by
    apply natDegree_sum_le_of_forall_le
    exact fun j _ => natDegree_mul_le_of_le (hP j) (hr j i)
  have hdP := top_deg_X_deriv (hP i)
  have hdq := top_deg_X_deriv (P := q) le_rfl
  have hdQ : S.Q.natDegree ≤ S.Q.natDegree := le_rfl
  have hleft := natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hdP hdQ) hsum
  have hright := natDegree_mul_le_of_le hdq hdQ
  rw [natDegree_mul hn (mul_ne_zero hn S.hQ), natDegree_mul hn S.hQ]
  unfold thetaNum
  constructor
  · exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le le_rfl hleft) (natDegree_mul_le_of_le (hP i) hright))
  · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le le_rfl hleft,
      coeff_mul_add_eq_of_natDegree_le (hP i) hright, coeff_add,
      coeff_mul_add_eq_of_natDegree_le hdP hdQ, coeff_mul_add_eq_of_natDegree_le hdq hdQ,
      finsetSum_coeff, top_coeff_X_deriv, top_coeff_X_deriv, coeff_natDegree, coeff_natDegree]
    have hs : (∑ j, (P j * S.C j i).coeff (q.natDegree + S.Q.natDegree)) =
        ∑ j, (P j).coeff q.natDegree * (S.C j i).coeff S.Q.natDegree :=
      sum_congr rfl fun j _ => coeff_mul_add_eq_of_natDegree_le (hP j) (hr j i)
    rw [hs]
    ring

private lemma thetaNum_series {q : ℤ[X]} {c : ℤ} {u : PowerSeries ℤ}
    {P : Fin r → ℤ[X]}
    (h : (c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
          ∑ i, (P i : PowerSeries ℤ) * S.Y i) :
    (c : PowerSeries ℤ) * ((q * (q * S.Q) : ℤ[X]) : PowerSeries ℤ) * theta u =
      ∑ i, (S.thetaNum q P i : PowerSeries ℤ) * S.Y i := by
  have hs : (S.Q : PowerSeries ℤ) * theta (∑ i, (P i : PowerSeries ℤ) * S.Y i) =
      ∑ i, ((S.Q : PowerSeries ℤ) * theta (P i : PowerSeries ℤ) +
        ∑ j, (P j : PowerSeries ℤ) * (S.C j i : PowerSeries ℤ)) * S.Y i := by
    simpa only [Nat.cast_zero, zero_mul, sub_zero] using
      theta_system_sum S.Q S.Y (fun i => (P i : PowerSeries ℤ))
        (fun i j => (S.C i j : PowerSeries ℤ)) S.sys 0
  calc
    _ = (q : PowerSeries ℤ) * ((S.Q : PowerSeries ℤ) *
          theta ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u)) -
          (theta (q : PowerSeries ℤ) * S.Q) *
          ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u) := by
      simp only [Polynomial.coe_mul, theta_mul, theta_intCast]
      ring
    _ = _ := by
      rw [h, hs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [thetaNum, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, top_coe_sum, theta_polynomial]
      ring

theorem top_theta [Fact p.Prime] (hr : S.Regular)
    (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v) :
    S.Top p (theta u) (Matrix.vecMul v S.A) := by
  obtain ⟨c,q,hc,hq',P,hP,he,hv⟩ := hu
  have hn : q ≠ 0 := by
    rintro rfl
    exact hq' (by simp)
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  refine ⟨c, q * (q * S.Q), hc, ?_, S.thetaNum q P,
    fun i => (S.thetaNum_data hr hn hP i).1, S.thetaNum_series he, ?_⟩
  · rw [leadingCoeff_mul, leadingCoeff_mul]
    exact hp.not_dvd_mul hq' (hp.not_dvd_mul hq' hq)
  · intro i
    rw [(S.thetaNum_data hr hn hP i).2, leadingCoeff_mul, leadingCoeff_mul,
      Matrix.vecMul_apply_eq_sum]
    simp only [Int.cast_mul, Int.cast_sum, hv, A, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hQ' : (S.Q.leadingCoeff : ℚ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr S.hQ
    field_simp

/-- A vanishing value on the fibre permits multiplication by X. -/
theorem top_shift {u : PowerSeries ℤ} (h : S.Top p u 0) :
    PeakTop p S.Y (PowerSeries.X * u) := by
  obtain ⟨c,q,hc,hq,P,hP,he,hv⟩ := h
  refine ⟨c,q,hc,hq,fun i => X * P i, ?_, ?_⟩
  · intro i
    by_cases hi : P i = 0
    · simp [hi]
    have hzero : (P i).coeff q.natDegree = 0 := by
      have := hv i
      simp at this
      exact this
    have hlt : (P i).natDegree < q.natDegree := by
      refine lt_of_le_of_ne (hP i) ?_
      intro hdeg
      rw [← hdeg, coeff_natDegree] at hzero
      exact leadingCoeff_ne_zero.mpr hi hzero
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  · rw [mul_left_comm, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coe_mul, Polynomial.coe_X, mul_assoc]

end Ruzsa.EulerData

