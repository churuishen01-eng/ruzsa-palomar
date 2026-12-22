module

public import Mathlib
public import Ruzsa.Primes

@[expose] public section

/-!
Finding a prime with a long enough plateau in the weighted-denominator bound.
-/

open Finset Filter

namespace Ruzsa

private noncomputable def wt (w : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x+1)).filter Nat.Prime, (w p : ℝ) * Real.log p

private theorem wt_nonneg (w : ℕ → ℕ) (x : ℕ) :
    0 ≤ wt w x := by
  refine Finset.sum_nonneg fun p hp => mul_nonneg (by positivity) ?_
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

private theorem wt_mono (w : ℕ → ℕ) : Monotone (wt w) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter Nat.Prime (Finset.range_mono (Nat.succ_le_succ hxy)))
  intro p hp _
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))

/-- Every sufficiently large interval (n,4n] has prime log-mass at least n. -/
theorem log_primorial_block :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤
        Real.log (primorial (4*n)) - Real.log (primorial n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (log_primorial_lower_eventually (3/4) (by norm_num))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := hN (4*n) (by omega)
  push_cast at hl
  linarith [log_primorial_upper n,
    mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ n)]

private theorem wt_step {w : ℕ → ℕ} {D L n : ℕ} (hn : 0 < n)
    (hblock : (n : ℝ) ≤ Real.log (primorial (4*n)) - Real.log (primorial n))
    (hcap : 2*D*(4*n) ≤ L)
    (hbad : ∀ p : ℕ, p.Prime → n < p → p ≤ 4*n → L < (w p+1)*p*D) :
    (L : ℝ) ≤ 8*(D : ℝ)*(wt w (4*n) - wt w n) := by
  have hsub : (Finset.range (n+1)).filter Nat.Prime ⊆
      (Finset.range (4*n+1)).filter Nat.Prime :=
    Finset.filter_subset_filter Nat.Prime (Finset.range_mono (by omega))
  have hpt : (L : ℝ) *
        (Real.log (primorial (4*n)) - Real.log (primorial n)) ≤
      (8*(D : ℝ)*n) * (wt w (4*n) - wt w n) := by
    unfold wt
    rw [log_primorial_eq, log_primorial_eq, ← Finset.sum_sdiff_eq_sub hsub,
        ← Finset.sum_sdiff_eq_sub hsub, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hbig,hsmall⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpb,hprime⟩ := Finset.mem_filter.mp hbig
    have hnp : n < p := by
      by_contra! hle
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)
    have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpb)
    have hl : L ≤ 8*D*n*w p := by
      have h := hbad p hprime hnp hpn
      have h1 := Nat.mul_le_mul_right D (Nat.mul_le_mul_left (w p+1) hpn)
      nlinarith
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hprime.one_le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hlog
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_left₀ hn').mp
  linarith [mul_le_mul_of_nonneg_left hblock (by positivity : (0:ℝ) ≤ L)]

/-- A weighted prime budget leaves a prime for which the denominator chain
has enough steps to stabilize. The optional lower cutoff B is arbitrary. -/
theorem good_prime (C D B : ℕ) (hD : 0 < D) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ w : ℕ → ℕ,
      (∑ p ∈ (Finset.range (L+1)).filter Nat.Prime, (w p : ℝ) * Real.log p) ≤ (C : ℝ) * L →
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ L ∧ D * L < p^2 ∧ (w p + 1)*p*D ≤ L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 log_primorial_block
  let k : ℕ := 8*D*C + 1
  let m : ℕ := 2*D*4^k
  have hm : 0 < m := by dsimp [m]; positivity
  filter_upwards [eventually_ge_atTop ((1 + N + B + 2*D*m) * m)] with L hL
  intro w hwt
  change wt w L ≤ (C : ℝ) * L at hwt
  let n := L/m
  have hn : 1 + N + B + 2*D*m ≤ n := (Nat.le_div_iff_mul_le hm).mpr hL
  have hpos : 0 < n := by omega
  have hn2 : D * L < n^2 := by
    have h1 : L < m*(n+1) := Nat.lt_mul_div_succ L hm
    calc
      D*L < D*(m*(n+1)) := Nat.mul_lt_mul_of_pos_left h1 hD
      _ ≤ (2*D*m)*n := by nlinarith [Nat.mul_le_mul_left (D*m) hpos]
      _ ≤ n^2 := by
        have h : 2*D*m ≤ n := by omega
        simpa [pow_two] using Nat.mul_le_mul_right n h
  have hcap (i : ℕ) (hi : i ≤ k) : 2*D*(4^i*n) ≤ L := by
    calc
      2*D*(4^i*n) ≤ 2*D*(4^k*n) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) hi))
      _ = m*n := by dsimp [m]; ring
      _ ≤ L := Nat.mul_div_le L m
  have hle (i : ℕ) (hi : i ≤ k) : 4^i*n ≤ L :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*D)) (hcap i hi)
  by_contra hnone
  have hind (i : ℕ) (hi : i ≤ k) :
      (i : ℝ)*L ≤ 8*(D : ℝ)*wt w (4^i*n) := by
    induction i with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul] using
        mul_nonneg (show 0 ≤ 8*(D : ℝ) by positivity) (wt_nonneg w (4^0*n))
    | succ i ih =>
      have hni : n ≤ 4^i*n := Nat.le_mul_of_pos_left _ (by positivity)
      have hn0 : 0 < 4^i*n := hpos.trans_le hni
      have he : 4^(i+1)*n = 4*(4^i*n) := by ring
      have hc := hcap (i+1) hi
      rw [he] at hc
      have hs := hle (i+1) hi
      rw [he] at hs
      have hstep := wt_step (w:=w) hn0 (hN _ (show N ≤ 4^i*n by omega)) hc (by
        intro p hp hnp hpb
        exact Nat.lt_of_not_ge fun hlast =>
          hnone ⟨p,hp,by omega,hpb.trans hs,hn2.trans_le (Nat.pow_le_pow_left
            (show n ≤ p by omega) 2),hlast⟩)
      rw [he, Nat.cast_add, Nat.cast_one]
      linarith [ih (by omega)]
  have hfin := (hind k le_rfl).trans (mul_le_mul_of_nonneg_left
    ((wt_mono w (hle k le_rfl)).trans hwt) (show 0 ≤ 8*(D:ℝ) by positivity))
  have hL0 : (0:ℝ) < L := by
    exact_mod_cast (by have := hle 0 (by omega); simp at this; omega : 0 < L)
  dsimp [k] at hfin
  push_cast at hfin
  linarith

/-- The prime valuations used up to any cutoff cost at most the log of the
common denominator. At zero both sides are zero by mathlib's conventions. -/
theorem prime_weight_le_log (d L : ℕ) :
    (∑ p ∈ (Finset.range (L+1)).filter Nat.Prime,
        (padicValNat p d : ℝ) * Real.log p) ≤ Real.log d := by
  by_cases hd : d = 0
  · simp [hd, Nat.padicValNat_def]
  let s := (Finset.range (L+1)).filter Nat.Prime
  let f (p : ℕ) := (d.factorization p : ℝ) * Real.log p
  have hlog : (∑ p ∈ d.primeFactors, f p) = Real.log d := by
    have hdprod : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ)^d.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hd
    rw [hdprod, Real.log_prod]
    · simp only [f, Real.log_pow]
    intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)
  calc
    _ = ∑ p ∈ s, f p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [f, Nat.padicValNat_def, Nat.multiplicity_eq_factorization
        (Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ s ∩ d.primeFactors, f p := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun p hp hp' => ?_)
      have hn : ¬ p ∣ d := fun h => hp' (Finset.mem_inter.mpr
        ⟨hp, Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2,h,hd⟩⟩)
      simp [f, Nat.factorization_eq_zero_of_not_dvd hn]
    _ ≤ ∑ p ∈ d.primeFactors, f p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun p hp _ => ?_)
      exact mul_nonneg (by positivity) (Real.log_nonneg
        (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))
    _ = _ := hlog

/-- The common-denominator version of the plateau lemma, with the extra
square margin used in the two-digit comparison. -/
theorem good_prime_of_exp (C : ℝ) (r q D B : ℕ) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ d : ℕ, (d : ℝ) ≤ Real.exp (C * L) →
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ L ∧ (p+(r+1)*L*q)*D+D < p^2 ∧
        (padicValNat p d+1)*p*(r+2) ≤ L := by
  let K : ℕ := (2+(r+1)*q)*D+(r+2)
  have hK : 0 < K := by dsimp [K]; omega
  filter_upwards [good_prime ⌈C⌉₊ K B hK, eventually_ge_atTop 1] with L hL h1
  intro d hd
  have hbd : Real.log d ≤ (⌈C⌉₊ : ℝ) * L := by
    by_cases hz : d = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    have hp : (0:ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    exact (Real.log_le_log hp hd).trans (by
      rw [Real.log_exp]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
  obtain ⟨p,hp,hpB,hpL,hlarge,hsmall⟩ :=
    hL (fun p => padicValNat p d) ((prime_weight_le_log d L).trans hbd)
  refine ⟨p,hp,hpB,hpL,lt_of_le_of_lt ?_ hlarge,le_trans ?_ hsmall⟩
  · dsimp [K]
    nlinarith [Nat.mul_le_mul_right D hpL,
      Nat.mul_le_mul_left D h1]
  · exact Nat.mul_le_mul_left _ (by dsimp [K]; omega)

end Ruzsa

