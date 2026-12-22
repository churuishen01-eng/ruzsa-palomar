module

public import Ruzsa.System

@[expose] public section

/-! Additivity and uniqueness for the leading value of an Euler-system row. -/

namespace Ruzsa.EulerData

open Polynomial Finset

variable {r p : ℕ} (S : EulerData r) [Fact p.Prime]

private lemma top_coeff_product (a b : ℤ[X]) {D : ℕ} (h : b.natDegree ≤ D) :
    (a*b).coeff (a.natDegree + D) = a.leadingCoeff * b.coeff D := by
  rcases h.eq_or_lt with he|hlt
  · subst D
    rw [Polynomial.coeff_mul_degree_add_degree, Polynomial.coeff_natDegree]
  · have hab : (a*b).natDegree < a.natDegree + D :=
      Polynomial.natDegree_mul_le.trans_lt (Nat.add_lt_add_left hlt _)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hab,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

private lemma top_cast_C (z : ℤ) :
    ((Polynomial.C z : ℤ[X]) : PowerSeries ℤ) = (z : PowerSeries ℤ) := by
  rw [Polynomial.coe_C]
  simp

omit [Fact p.Prime] in
theorem top_const_mul (z : ℤ) {u v} (h : S.Top p u v) :
    S.Top p ((z : PowerSeries ℤ) * u) ((z : ℚ) • v) := by
  obtain ⟨c,q,hc,hq,P,hP,hu,hv⟩ := h
  refine ⟨c,q,hc,hq,fun i => Polynomial.C z * P i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hP i),?_,?_⟩
  · rw [mul_left_comm,hu,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Polynomial.coe_mul,top_cast_C,mul_assoc])
  · intro i
    rw [Polynomial.coeff_C_mul,Int.cast_mul,hv,Pi.smul_apply,smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem top_remove (z : ℤ) (hz : z ≠ 0) {u v}
    (h : S.Top p ((z : PowerSeries ℤ) * u) ((z : ℚ) • v)) :
    S.Top p u v := by
  obtain ⟨c,q,hc,hq,P,hP,hu,hv⟩ := h
  refine ⟨c*z,q,mul_ne_zero hc hz,hq,P,hP,?_,?_⟩
  · rw [← hu, Int.cast_mul]
    ring
  · intro i
    rw [hv,Int.cast_mul,Pi.smul_apply,smul_eq_mul]
    ring

theorem top_add {u u' v v'} (h : S.Top p u v) (k : S.Top p u' v') :
    S.Top p (u + u') (v + v') := by
  obtain ⟨c,q,hc,hq,P,hP,hu,hv⟩ := h
  obtain ⟨d,s,hd,hs,R,hR,hu',hv'⟩ := k
  have hq0 : q ≠ 0 := by
    intro h
    exact hq (by simp [h])
  have hs0 : s ≠ 0 := by
    intro h
    exact hs (by simp [h])
  have hdeg := Polynomial.natDegree_mul hq0 hs0
  refine ⟨c*d,q*s,mul_ne_zero hc hd,?_,
    fun i => Polynomial.C d * (s * P i) + Polynomial.C c * (q * R i),?_,?_,?_⟩
  · rw [Polynomial.leadingCoeff_mul]
    exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_mul hq hs
  · intro i
    rw [hdeg]
    refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
      rw [Nat.add_comm]
      exact Nat.add_le_add_right (hP i) _
    · exact (Polynomial.natDegree_C_mul_le ..).trans
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left (hR i) _))
  · rw [Int.cast_mul,Polynomial.coe_mul]
    calc
      _ = (d : PowerSeries ℤ) * s * ((c : PowerSeries ℤ) * q * u) +
          (c : PowerSeries ℤ) * q * ((d : PowerSeries ℤ) * s * u') := by ring
      _ = _ := by
        rw [hu,hu',Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul,
            Polynomial.coe_mul,Polynomial.coe_mul,top_cast_C,top_cast_C]
        ring
  · intro i
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
      hdeg,Polynomial.leadingCoeff_mul,top_coeff_product _ _ (hR i),
      Nat.add_comm q.natDegree s.natDegree,top_coeff_product _ _ (hP i)]
    simp only [Int.cast_add, Int.cast_mul, Pi.add_apply, hv, hv']
    ring

theorem top_unique {u v w} (h : S.Top p u v) (k : S.Top p u w) : v = w := by
  have h0 : S.Top p 0 (v - w) := by
    simpa [sub_eq_add_neg] using S.top_add h (S.top_const_mul (-1) k)
  obtain ⟨c,q,hc,hq,P,-,hP,hv⟩ := h0
  rw [mul_zero] at hP
  have hvanish := S.indep P hP.symm
  have hq0 : q.leadingCoeff ≠ 0 := by
    intro hzero
    exact hq (hzero.symm ▸ dvd_zero _)
  have hn : (c:ℚ) * q.leadingCoeff ≠ 0 := by exact_mod_cast mul_ne_zero hc hq0
  apply sub_eq_zero.mp
  funext i
  exact (mul_eq_zero.mp (by simpa [hvanish] using (hv i).symm :
     (c:ℚ) * q.leadingCoeff * (v - w) i = 0)).resolve_left hn

end Ruzsa.EulerData

