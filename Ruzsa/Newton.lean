module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Integer forward differences and the Newton expansion

A primary congruence at a prime gives divisibility of all differences of
order at least that prime. For the converse step, only finitely many
orders at each prime need to be controlled: the same cutoff and
arbitrarily large primes suffice.
-/

namespace Ruzsa

open Finset

/-- The initial forward difference of order n. -/
def newton (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((fwdDiff (1 : ℕ))^[n] a) 0

theorem newton_eq_sum (a : ℕ → ℤ) (n : ℕ) :
    newton a n = ∑ i ∈ range (n + 1), ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) * a i := by
  simpa only [newton, zsmul_eq_mul, smul_eq_mul, mul_one, zero_add] using
    (fwdDiff_iter_eq_sum_shift (1 : ℕ) a n 0)

theorem newton_inversion (a : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℤ) * newton a i = a n := by
  simpa only [newton, nsmul_eq_mul, smul_eq_mul, mul_one, zero_add] using
    (shift_eq_sum_fwdDiff_iter (1 : ℕ) a n 0).symm

theorem newton_of_binom_sum (b : ℕ → ℤ) (n : ℕ) :
    newton (fun m => ∑ i ∈ range (m + 1), (m.choose i : ℤ) * b i) n = b n := by
  let f : ℕ → ℤ := fun m => ∑ i ∈ range (m + 1), (m.choose i : ℤ) * b i
  change newton f n = b n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := newton_inversion f n
    change (∑ i ∈ range (n + 1), (n.choose i : ℤ) * newton f i) =
        ∑ i ∈ range (n + 1), (n.choose i : ℤ) * b i at h
    have hs : (∑ i ∈ range n, (n.choose i : ℤ) * newton f i) =
        ∑ i ∈ range n, (n.choose i : ℤ) * b i := by
      exact sum_congr rfl fun i hi => congrArg (fun x : ℤ => (n.choose i : ℤ) * x)
        (ih i (mem_range.mp hi))
    simp only [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hs] at h
    exact add_left_cancel h

/-- The prime step at an arbitrary initial index, including the prime 2. -/
theorem prime_dvd_fwdDiff_self (a : ℕ → ℤ) {p : ℕ} (hp : p.Prime)
    (ha : ∀ k : ℕ, (p : ℤ) ∣ a (k + p) - a k) (n : ℕ) :
    (p : ℤ) ∣ ((fwdDiff (1 : ℕ))^[p] a) n := by
  let b : ℕ → ℤ := fun k => a k - a n
  have he : fwdDiff (1 : ℕ) b = fwdDiff (1 : ℕ) a := by
    funext k
    simp [b, fwdDiff]
  have hit : ((fwdDiff (1 : ℕ))^[p] b) n = ((fwdDiff (1 : ℕ))^[p] a) n := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp only [hm, Function.iterate_succ_apply, he]
  rw [← hit, fwdDiff_iter_eq_sum_shift]
  apply Finset.dvd_sum
  intro i hi
  simp only [smul_eq_mul, mul_one, b]
  by_cases hzero : i = 0
  · simp [hzero]
  by_cases heq : i = p
  · subst i
    exact dvd_mul_of_dvd_right (ha n) _
  have hlt : i < p := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) heq
  have hd : (p : ℤ) ∣ (p.choose i : ℤ) := by
    exact_mod_cast hp.dvd_choose_self hzero hlt
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

theorem prime_dvd_fwdDiff (a : ℕ → ℤ) {p n : ℕ} (hp : p.Prime)
    (ha : ∀ k : ℕ, (p : ℤ) ∣ a (k + p) - a k) (hn : p ≤ n) (k : ℕ) :
    (p : ℤ) ∣ ((fwdDiff (1 : ℕ))^[n] a) k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => exact prime_dvd_fwdDiff_self a hp ha k
  | succ n hn ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_sub (ih (k + 1)) (ih k)

theorem prime_dvd_newton (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n + p) - a n)
    {p n : ℕ} (hp : p.Prime) (hn : p ≤ n) : (p : ℤ) ∣ newton a n :=
  prime_dvd_fwdDiff a hp (ha p hp) hn 0

/-- Uniform finite intervals d ≤ n < p suffice; nothing is required at n ≥ p. -/
theorem newton_zero_of_infinite_primes (a : ℕ → ℤ) (d : ℕ)
    (h : Set.Infinite {p : ℕ | p.Prime ∧
      ∀ n : ℕ, d ≤ n → n < p → (p : ℤ) ∣ newton a n}) :
    ∀ n : ℕ, d ≤ n → newton a n = 0 := by
  intro n hn
  by_contra hne
  obtain ⟨p, hp, hgt⟩ := h.exists_gt (max n (newton a n).natAbs)
  have hd := hp.2 n hn ((le_max_left _ _).trans_lt hgt)
  have hd' : p ∣ (newton a n).natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hd)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd'
  exact (not_lt_of_ge hle) ((le_max_right _ _).trans_lt hgt)

/-- Explicit polynomial interpolation once the initial differences terminate. -/
theorem polynomial_of_eventually_newton_zero (a : ℕ → ℤ)
    (h : ∃ D : ℕ, ∀ n : ℕ, D ≤ n → newton a n = 0) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  obtain ⟨D, hD⟩ := h
  let F : ℕ → Polynomial ℚ := fun i =>
    descPochhammer ℚ i * Polynomial.C ((newton a i : ℚ) / (i.factorial : ℚ))
  refine ⟨∑ i ∈ range D, F i, ?_⟩
  intro n
  have hf (i : ℕ) : (F i).eval (n : ℚ) = (n.choose i : ℚ) * (newton a i : ℚ) := by
    simp only [F, Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_choose_eq_descPochhammer_div]
    ring
  rw [Polynomial.eval_finsetSum]
  simp_rw [hf]
  have hs : (∑ i ∈ range D, (n.choose i : ℚ) * (newton a i : ℚ)) =
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * (newton a i : ℚ) := by
    rcases le_total D (n + 1) with hle | hle
    · refine sum_subset (range_mono hle) ?_
      intro i _ hi
      simp [hD i (Nat.le_of_not_lt (mt mem_range.mpr hi))]
    · symm
      refine sum_subset (range_mono hle) ?_
      intro i _ hi
      have hlt : n < i := Nat.le_of_not_lt (mt mem_range.mpr hi)
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hs]
  exact_mod_cast newton_inversion a n

theorem polynomial_of_infinite_primes (a : ℕ → ℤ) (d : ℕ)
    (h : Set.Infinite {p : ℕ | p.Prime ∧
      ∀ n : ℕ, d ≤ n → n < p → (p : ℤ) ∣ newton a n}) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) :=
  polynomial_of_eventually_newton_zero a ⟨d, newton_zero_of_infinite_primes a d h⟩

end Ruzsa

