module

public import Mathlib
public import Ruzsa.Growth

@[expose] public section

/-!
An endpoint example for all moduli, independent of the rigidity theorem.
The coefficient at level n is a multiple of lcm(1,...,n). The unit diagonal
of the Newton transform lets us put the nth value in [lcm,2*lcm).
-/

open Filter Finset
open scoped ENNReal Polynomial Topology

namespace Ruzsa

/-- Multiplying the jth binomial polynomial by lcm(1,...,j) makes it
congruence preserving for every modulus, including the trivial zero step. -/
theorem endpoint_choose_dvd (k n j : ℕ) :
    (k : ℤ) ∣ (((n+k).choose j : ℤ) - n.choose j) * (Nat.lcmUpto j : ℤ) := by
  rw [Nat.add_comm n k, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, tsub_zero, one_mul, Nat.cast_add, add_sub_cancel_right,
    Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i < j := Finset.mem_range.mp hi
  have hd : i+1 ∣ Nat.lcmUpto j := by
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by omega,hi'⟩)
  have hbase : k ∣ k.choose (i+1) * (i+1) := by
    cases k with
    | zero => simp
    | succ m =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _
  have hp : (k:ℤ) ∣ (k.choose (i+1):ℤ) * (Nat.lcmUpto j : ℤ) := by
    exact_mod_cast dvd_trans hbase (Nat.mul_dvd_mul_left _ hd)
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left hp _

def endpointCoeff (n : ℕ) : ℤ :=
  let s := ∑ j : Fin n, (n.choose j.val : ℤ) * endpointCoeff j.val
  let l := (Nat.lcmUpto n : ℤ)
  l * (1 - s / l)
termination_by n
decreasing_by exact j.isLt

private theorem endpointCoeff_eq (n : ℕ) :
    endpointCoeff n = (Nat.lcmUpto n : ℤ) *
      (1 - (∑ j ∈ range n, (n.choose j : ℤ) * endpointCoeff j) / Nat.lcmUpto n) := by
  rw [endpointCoeff, ← Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℤ) * endpointCoeff j) n]

/-- A positive integer sequence at the critical growth rate. -/
def endpointSeq (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * endpointCoeff j

theorem endpointSeq_bounds (n : ℕ) :
    (Nat.lcmUpto n : ℤ) ≤ endpointSeq n ∧
      endpointSeq n < 2 * (Nat.lcmUpto n : ℤ) := by
  let s := ∑ j ∈ range n, (n.choose j : ℤ) * endpointCoeff j
  let l := (Nat.lcmUpto n : ℤ)
  have hl : 0 < l := by dsimp [l]; exact_mod_cast Nat.lcmUpto_pos n
  have he : endpointSeq n = l + s % l := by
    rw [endpointSeq, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,one_mul,
      endpointCoeff_eq n]
    change s + l * (1 - s / l) = l + s % l
    rw [Int.emod_def]
    ring
  rw [he]
  change l ≤ l + s%l ∧ l + s%l < 2*l
  constructor <;> linarith [Int.emod_nonneg s hl.ne', Int.emod_lt_of_pos s hl]

private theorem endpointSeq_longer (n m : ℕ) (hnm : n ≤ m) :
    endpointSeq n = ∑ j ∈ range (m+1), (n.choose j : ℤ) * endpointCoeff j := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm))
  intro j hj h
  have hnj : n < j := by
    simp only [Finset.mem_range] at h
    omega
  simp [Nat.choose_eq_zero_of_lt hnj]

theorem endpointSeq_congruence (k n : ℕ) :
    (k : ℤ) ∣ endpointSeq (n+k) - endpointSeq n := by
  rw [endpointSeq_longer n (n+k) (Nat.le_add_right _ _),endpointSeq,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← sub_mul, endpointCoeff_eq j, ← mul_assoc]
  exact dvd_mul_of_dvd_left (endpoint_choose_dvd k n j) _

private theorem endpointSeq_abs (n : ℕ) :
    Nat.lcmUpto n ≤ (endpointSeq n).natAbs ∧
      (endpointSeq n).natAbs ≤ 2 * Nat.lcmUpto n := by
  obtain ⟨hlo,hhi⟩ := endpointSeq_bounds n
  have hp : 0 ≤ endpointSeq n := le_trans (Int.natCast_nonneg _) hlo
  have h : (Nat.lcmUpto n : ℤ) ≤ ((endpointSeq n).natAbs:ℤ) ∧
      ((endpointSeq n).natAbs:ℤ) ≤ 2 * (Nat.lcmUpto n : ℤ) := by
    rw [Int.natAbs_of_nonneg hp]
    exact ⟨hlo,hhi.le⟩
  exact_mod_cast h

theorem endpointSeq_root :
    Tendsto (fun n : ℕ => ((endpointSeq n).natAbs : ℝ) ^ (1/(n:ℝ))) atTop
      (𝓝 (Real.exp 1)) :=
  root_tendsto_lcmUpto_sandwich _ (Eventually.of_forall endpointSeq_abs)

theorem endpointSeq_limsup :
    Filter.limsup (fun n : ℕ => ((endpointSeq n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) :=
  limsup_root_eq_of_tendsto endpointSeq endpointSeq_root

private theorem polynomial_small (P : ℝ[X]) :
    Tendsto (fun n : ℕ => P.eval (n : ℝ) / (2:ℝ)^n) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval_add,add_div,add_zero] using hP.add hQ
  | monomial n a =>
    simpa only [Polynomial.eval_monomial,mul_div_assoc,mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : 1 < (2:ℝ))).const_mul a

/-- Even eventual equality to a real polynomial is impossible. -/
theorem endpointSeq_not_eventually_real (P : ℝ[X]) :
    ¬ ∀ᶠ n : ℕ in atTop, (endpointSeq n : ℝ) = P.eval (n:ℝ) := by
  intro h
  obtain ⟨n,hn,he,hlt⟩ := ((eventually_ge_atTop (7:ℕ)).and
    (h.and ((polynomial_small P).eventually_lt_const (by norm_num : (0:ℝ)<1)))).exists
  have hpow : (2:ℤ)^n ≤ endpointSeq n :=
    le_trans (by exact_mod_cast Chebyshev.two_pow_le_lcmUpto hn) (endpointSeq_bounds n).1
  have hpow' : (2:ℝ)^n ≤ (endpointSeq n : ℝ) := by exact_mod_cast hpow
  rw [he] at hpow'
  exact hlt.not_ge (by simpa only [one_mul] using
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (by simpa only [one_mul] using hpow'))

theorem endpointSeq_not_eventually_rat (P : ℚ[X]) :
    ¬ ∀ᶠ n : ℕ in atTop, (endpointSeq n : ℚ) = P.eval (n:ℚ) := by
  intro h
  apply endpointSeq_not_eventually_real (P.map (Rat.castHom ℝ))
  filter_upwards [h] with n hn
  have hr := Polynomial.eval_map_apply (p:=P) (Rat.castHom ℝ) (n : ℚ)
  rw [← hn] at hr
  simpa using hr.symm

/-- The endpoint is sharp for the original all-moduli assertion. -/
theorem ruzsa_sharpness :
    ∃ a : ℕ → ℤ,
      (∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n) ∧
      Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop =
        ENNReal.ofReal (Real.exp 1) ∧
      ¬ ∃ P : ℚ[X], ∀ n : ℕ, (a n : ℚ) = P.eval (n:ℚ) := by
  refine ⟨endpointSeq,endpointSeq_congruence,endpointSeq_limsup,?_⟩
  rintro ⟨P,hP⟩
  exact endpointSeq_not_eventually_rat P (Eventually.of_forall hP)

end Ruzsa

