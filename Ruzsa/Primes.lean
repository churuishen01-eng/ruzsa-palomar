module

public import Mathlib

@[expose] public section

/-!
Prime-product estimates for the finite rank argument.
The only asymptotic prime input is mathlib's `Nat.tendsto_log_primorial_div_atTop`.
-/

open Finset Filter

namespace Ruzsa

theorem log_primorial_eq (n : ℕ) :
    Real.log (primorial n) =
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p := by
  rw [primorial, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

theorem log_primorial_nonneg (n : ℕ) : 0 ≤ Real.log (primorial n) := by
  exact Real.log_nonneg (by exact_mod_cast (primorial_pos n))

theorem log_primorial_upper (n : ℕ) :
    Real.log (primorial n) ≤ Real.log 4 * n := by
  have h : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hp : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  simpa only [Real.log_pow, mul_comm] using Real.log_le_log hp h

theorem log_primorial_lower_eventually (u : ℝ) (hu : u < 1) :
    ∀ᶠ n : ℕ in atTop, u * n ≤ Real.log (primorial n) := by
  filter_upwards [Nat.tendsto_log_primorial_div_atTop.eventually_const_lt hu,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  exact ((lt_div_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n)).mp hn).le

theorem log_primorial_lower (u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, u * n ≤ Real.log (primorial n) + A := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (log_primorial_lower_eventually u hu)
  refine ⟨u * N, by positivity, ?_⟩
  intro n
  rcases le_total N n with h|h
  · exact (hN n h).trans (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hu0).trans
      (le_add_of_nonneg_left (log_primorial_nonneg n))

theorem prime_tail_pos (R n : ℕ) :
    0 < ∏ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ R < p), (p : ℝ) := by
  refine Finset.prod_pos ?_
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos

theorem log_primorial_le_tail (R n : ℕ) :
    Real.log (primorial n) ≤
      Real.log (∏ p ∈ (Finset.range (n+1)).filter
        (fun p => p.Prime ∧ R < p), (p : ℝ)) + Real.log (primorial R) := by
  rw [log_primorial_eq n, log_primorial_eq R, Real.log_prod (f := fun p : ℕ => (p : ℝ))
    (fun p hp => (show 0 < (p : ℝ) by
      exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos).ne')]
  let s := (Finset.range (n+1)).filter Nat.Prime
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun p => R < p)
    (fun p => Real.log (p : ℝ))
  rw [show s.filter (fun p => R < p) =
      (Finset.range (n+1)).filter (fun p => p.Prime ∧ R < p) by
        ext p; simp [s, and_assoc]] at hsplit
  refine hsplit.symm.le.trans (add_le_add le_rfl ?_)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpm,hpR⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (mem_filter.mp hpm).2⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

/-- A quadratic cost for any list of distinct nonnegative labels. -/
theorem rank_card_bound {d : ℕ} (n : Fin d → ℕ) (hn : Function.Injective n) :
    d*d ≤ 4 * (∑ i, n i) + 1 := by
  classical
  let m := d / 2
  let s := Finset.univ.filter (fun i : Fin d => n i < m)
  have hs : s.card ≤ m := by
    have h : s.card ≤ (Finset.range m).card := by
      apply Finset.card_le_card_of_injOn n _ hn.injOn
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    simpa using h
  have htotal : d * m ≤ (∑ i, n i) + m * m := by
    calc
      d*m = ∑ _i : Fin d, m := by simp
      _ ≤ ∑ i, (n i + if n i < m then m else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> omega
      _ = (∑ i, n i) + s.card * m := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [s]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  have hm : d = 2 * m ∨ d = 2 * m + 1 := by omega
  rcases hm with h|h <;> nlinarith

private theorem rank_log_factorial (a : ℝ) (ha : 0 < a) (d : ℕ) :
    Real.log (d.factorial : ℝ) ≤
      a * d * d + |Real.log a| * d := by
  rcases Nat.eq_zero_or_pos d with hd|hd
  · simp [hd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : Real.log d ≤ a * d + |Real.log a| := by
    have h := Real.log_le_sub_one_of_pos (mul_pos ha hd')
    rw [Real.log_mul ha.ne' hd'.ne'] at h
    linarith [neg_le_abs (Real.log a)]
  have hpow : (d.factorial : ℝ) ≤ (d : ℝ)^d := by
    exact_mod_cast Nat.factorial_le_pow d
  have hp : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  calc
    Real.log (d.factorial : ℝ) ≤ Real.log ((d : ℝ)^d) := Real.log_le_log hp hpow
    _ = d * Real.log d := Real.log_pow _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog hd'.le]

private theorem rank_real_bound {u t C : ℝ} (htu : t < u) :
    ∃ K : ℕ, ∀ {d R S : ℝ}, 1 ≤ d → 1 ≤ R → d*d ≤ 4*S+1 →
       u*S ≤ t*S + C*R*d + ((u-t)/16)*d*d → S ≤ (K : ℝ)*R*R := by
  let B : ℝ := 4*(|C|+u-t)/(u-t)
  have hB : 0 < B := by
    apply div_pos
    · linarith [abs_nonneg C]
    · linarith
  have hBeq : (u-t)*B = 4*(|C|+u-t) := by
    dsimp [B]
    field_simp
  obtain ⟨K,hK⟩ := exists_nat_gt (B*(4*B+1))
  refine ⟨K, ?_⟩
  intro d R S hd hR hdim hineq
  have hd0 : 0 < d := by linarith
  have hR0 : 0 < R := by linarith
  have hRd : 1 ≤ R*d := one_le_mul_of_one_le_of_one_le hR hd
  have hsmall : S ≤ B*R*d := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < u-t)).mp
    nlinarith [mul_le_mul_of_nonneg_left hdim (by linarith : 0 ≤ u-t),
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ R*d),
      mul_le_mul_of_nonneg_right hRd (by linarith : 0 ≤ u-t),
      congrArg (fun x : ℝ => x*R*d) hBeq, mul_nonneg (abs_nonneg C) (show 0 ≤ R*d by positivity)]
  have hdR : d ≤ (4*B+1)*R := by
    apply (mul_le_mul_iff_left₀ hd0).mp
    nlinarith [hsmall, hRd]
  calc
    S ≤ B*R*d := hsmall
    _ ≤ B*R*((4*B+1)*R) := mul_le_mul_of_nonneg_left hdR (by positivity)
    _ = (B*(4*B+1))*R*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK.le hR0.le) hR0.le

/-- A size bound for a nonzero minor subject to the prime divisibilities. -/
theorem rank_numeric (t C : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ K : ℕ, ∀ {d R : ℕ}, 1 ≤ R → ∀ n : Fin d → ℕ, Function.Injective n →
    (∏ i, (∏ p ∈ (Finset.range (n i + 1)).filter
      (fun p => p.Prime ∧ R < p), (p : ℝ))) ≤
      (Nat.factorial d : ℝ) * ∏ i, Real.exp (C * R + t * n i) →
      ∑ i, n i ≤ K * R * R := by
  let u := (1+t)/2
  have htu : t < u := by dsimp [u]; linarith
  have hu : u < 1 := by dsimp [u]; linarith
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  obtain ⟨A,hA,hAall⟩ := log_primorial_lower u hu0 hu
  let a := (u-t)/16
  have ha : 0 < a := by dsimp [a]; linarith
  let B := C + Real.log 4 + A + |Real.log a|
  obtain ⟨K,hK⟩ := rank_real_bound (C:=B) htu
  refine ⟨K, ?_⟩
  intro d R hR n hn hdet
  rcases Nat.eq_zero_or_pos d with hd|hd
  · subst d; simp
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  let f (i : Fin d) := ∏ p ∈ (Finset.range (n i + 1)).filter
      (fun p => p.Prime ∧ R < p), (p : ℝ)
  have hfp (i : Fin d) : 0 < f i := prime_tail_pos R (n i)
  have hbound : u*(∑ i, (n i : ℝ)) ≤ (∑ i, Real.log (f i)) +
      d * (Real.log 4 * R + A) := by
    calc
      _ = ∑ i, u * n i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (Real.log (f i) + (Real.log 4 * R + A)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := log_primorial_le_tail R (n i)
        change Real.log (primorial (n i)) ≤ Real.log (f i) + Real.log (primorial R) at h
        linarith [hAall (n i), log_primorial_upper R]
      _ = _ := by simp [Finset.sum_add_distrib, mul_add]
  have hdetlog := Real.log_le_log (Finset.prod_pos (fun i _ => hfp i)) hdet
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [Real.log_prod (fun i _ => (hfp i).ne'), Real.log_mul hfac.ne'
      (Finset.prod_pos (fun i _ => Real.exp_pos _)).ne',
      Real.log_prod (fun i _ => (Real.exp_pos _).ne')] at hdetlog
  simp only [Real.log_exp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hdetlog
  have hdimb : (d:ℝ)*d ≤ 4*(∑ i, (n i : ℝ))+1 := by
    exact_mod_cast rank_card_bound n hn
  have hfacb := rank_log_factorial a ha d
  have hineq : u*(∑ i, (n i : ℝ)) ≤ t*(∑ i, (n i : ℝ)) + B*R*d + a*d*d := by
    have hnn : 0 ≤ A + |Real.log a| := by positivity
    have hR' := mul_le_mul_of_nonneg_right hR1 (mul_nonneg hnn (show (0:ℝ) ≤ d by positivity))
    dsimp [B]
    nlinarith
  have h := hK hd1 hR1 hdimb hineq
  exact_mod_cast h

end Ruzsa

