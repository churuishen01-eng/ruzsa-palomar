module

public import Mathlib

@[expose] public section

/-!
Converting root-growth hypotheses to the exponential envelope, and the
corresponding estimates at the endpoint e.
-/

open Filter Finset
open scoped ENNReal Topology

namespace Ruzsa

/-- A real exponential envelope on a tail can be made global, with strictly
positive exponent less than one. -/
theorem growth_of_eventually_exp (a : ℕ → ℤ) {A t : ℝ} (ht : t < 1)
    (ha : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| ≤ Real.exp (A + t*n)) :
    ∃ B s : ℝ, 0 < s ∧ s < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+s*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  obtain ⟨s,hs,hs1⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num) ht)
  obtain ⟨hs0,hts⟩ := max_lt_iff.mp hs
  let U := ∑ n ∈ range N, |(a n : ℝ)|
  refine ⟨max A U,s,hs0,hs1,fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hu : |(a n : ℝ)| ≤ U :=
      Finset.single_le_sum (f:= fun i => |(a i : ℝ)|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr hn)
    exact (hu.trans (le_max_right A U)).trans (by
      linarith [Real.add_one_le_exp (max A U+s*n), mul_nonneg hs0.le (Nat.cast_nonneg n)])
  · apply (hN n hn).trans
    exact Real.exp_le_exp.mpr
      (add_le_add (le_max_left A U) (mul_le_mul_of_nonneg_right hts.le (by positivity)))

/-- Textbook geometric growth with a constant factor, only required on a tail. -/
theorem growth_of_geometric (a : ℕ → ℤ) {C x : ℝ}
    (_hC : 0 ≤ C) (hx : 0 ≤ x) (hxe : x < Real.exp 1)
    (ha : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| ≤ C * x^n) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  obtain ⟨y,hy,hye⟩ := exists_between (max_lt he hxe)
  obtain ⟨hy1,hxy⟩ := max_lt_iff.mp hy
  have hy0 : 0 < y := by linarith
  apply growth_of_eventually_exp a (A:=C) (t:=Real.log y)
    ((Real.log_lt_iff_lt_exp hy0).mpr hye)
  filter_upwards [ha] with n hn
  refine hn.trans ?_
  rw [Real.exp_add, mul_comm (Real.log y),Real.exp_natCast_mul,Real.exp_log hy0]
  exact mul_le_mul (by linarith [Real.add_one_le_exp C]) (pow_le_pow_left₀ hx hxy.le n)
    (by positivity) (Real.exp_pos _).le

/-- The nth-root tail test. The value assigned at index zero is immaterial. -/
theorem growth_of_eventually_root (a : ℕ → ℤ) {x : ℝ} (hx : 0 ≤ x)
    (hxe : x < Real.exp 1)
    (ha : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| ^ (1 / (n : ℝ)) ≤ x) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  apply growth_of_geometric a (C:=1) (by norm_num) hx hxe
  filter_upwards [ha,eventually_gt_atTop 0] with n hn hn0
  rw [one_div] at hn
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hn n
  rw [Real.rpow_inv_natCast_pow (abs_nonneg _) hn0.ne'] at h
  simpa only [one_mul] using h

/-- A real-valued limsup is used only together with its boundedness hypothesis. -/
theorem growth_of_real_limsup (a : ℕ → ℤ)
    (hb : BddAbove (Set.range (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ)))))
    (h : Filter.limsup (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ))) atTop < Real.exp 1) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  obtain ⟨x,hx,hxe⟩ := exists_between (max_lt (Real.exp_pos 1) h)
  obtain ⟨hx0,hx'⟩ := max_lt_iff.mp hx
  apply growth_of_eventually_root a hx0.le hxe
  obtain ⟨b,hb⟩ := hb
  have hm : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ))) :=
    isBoundedUnder_of_eventually_le (a:=b) (Eventually.of_forall fun n => hb ⟨n,rfl⟩)
  exact (eventually_lt_of_limsup_lt hx' hm).mono (fun _ hi => hi.le)

/-- The extended-real root limsup needs no a priori boundedness assumption. -/
theorem growth_of_limsup (a : ℕ → ℤ)
    (h : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  obtain ⟨x,hx,hxe⟩ := exists_between h
  have hxf : x ≠ ∞ := ne_of_lt (hxe.trans_le le_top)
  have hxlt : x.toReal < Real.exp 1 := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      (ENNReal.toReal_lt_toReal hxf ENNReal.ofReal_ne_top).mpr hxe
  apply growth_of_eventually_root a ENNReal.toReal_nonneg hxlt
  filter_upwards [eventually_lt_of_limsup_lt hx] with n hn
  have hreal := ENNReal.toReal_mono hxf hn.le
  simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Nat.cast_natAbs, Int.cast_abs]
    using hreal

/-- All positive moduli immediately imply the prime-modulus hypothesis. -/
theorem primary_of_congruence (a : ℕ → ℤ)
    (h : ∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n) :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n :=
  fun p _ n => h p n

/-- The same implication in modular-equality notation. -/
theorem primary_modEq_of_congruence (a : ℕ → ℤ)
    (h : ∀ k n : ℕ, 0 < k → (k : ℤ) ∣ a (n+k) - a n) :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, a (n+p) ≡ a n [ZMOD p] :=
  fun p hp n => (Int.modEq_iff_dvd.mpr (h p n hp.pos)).symm

/-- Multiplicative errors by a factor between one and two disappear
upon taking nth roots. -/
theorem root_tendsto_sandwich (a : ℕ → ℤ) {b : ℕ → ℕ}
    (hp : ∀ n, 0 < b n)
    (hb : Tendsto (fun n : ℕ => Real.log (b n) / n) atTop (𝓝 1))
    (ha : ∀ᶠ n : ℕ in atTop, b n ≤ (a n).natAbs ∧ (a n).natAbs ≤ 2 * b n) :
    Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1)) := by
  have ht : Tendsto (fun n : ℕ =>
      Real.log (b n) / (n:ℝ) + Real.log 2 / n) atTop (𝓝 1) := by
    simpa using hb.add (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log 2))
  have hu : Tendsto (fun n : ℕ => Real.log (a n).natAbs / n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht
    · filter_upwards [ha] with n hn
      exact div_le_div_of_nonneg_right (Real.log_le_log
        (by exact_mod_cast hp n) (by exact_mod_cast hn.1)) (Nat.cast_nonneg n)
    · filter_upwards [ha] with n hn
      have ha0 : (0 : ℝ) < (a n).natAbs := by exact_mod_cast (hp n).trans_le hn.1
      have hn' : ((a n).natAbs:ℝ) ≤ 2*(b n:ℝ) := by exact_mod_cast hn.2
      have hlog := Real.log_le_log ha0 hn'
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (hp n).ne')] at hlog
      rw [← add_div, add_comm]
      exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
  refine hu.rexp.congr' ?_
  filter_upwards [ha] with n hn
  have ha0 : (0 : ℝ) < (a n).natAbs := by exact_mod_cast (hp n).trans_le hn.1
  rw [Real.rpow_def_of_pos ha0, one_div, div_eq_mul_inv]

theorem root_tendsto_lcmUpto_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, Nat.lcmUpto n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * Nat.lcmUpto n) :
    Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1)) :=
  root_tendsto_sandwich a Nat.lcmUpto_pos Nat.tendsto_log_lcmUpto_div_atTop h

theorem root_tendsto_primorial_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, primorial n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * primorial n) :
    Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1)) :=
  root_tendsto_sandwich a primorial_pos Nat.tendsto_log_primorial_div_atTop h

theorem limsup_root_eq_of_tendsto (a : ℕ → ℤ)
    (h : Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1))) :
    Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) := by
  have ht := ENNReal.tendsto_ofReal h
  have h' : Tendsto (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp 1))) := by
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ENNReal.ofReal_natCast]
  exact h'.limsup_eq

theorem limsup_lcmUpto_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, Nat.lcmUpto n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * Nat.lcmUpto n) :
    Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) :=
  limsup_root_eq_of_tendsto a (root_tendsto_lcmUpto_sandwich a h)

theorem limsup_primorial_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, primorial n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * primorial n) :
    Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) :=
  limsup_root_eq_of_tendsto a (root_tendsto_primorial_sandwich a h)

end Ruzsa

