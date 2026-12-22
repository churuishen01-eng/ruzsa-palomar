module

public import Ruzsa.Binomial

@[expose] public section

/-!
# Recovering the second residue digit

At a common residue of two inputs, exactly one factor of the falling
product vanishes in the residue field.  Cancelling the product of the
remaining factors gives a comparison modulo the square of the prime.
-/

open Finset

namespace Ruzsa

private def fallProd (p : ℕ) (a b : ℤ) : ℤ :=
  ∏ i ∈ range p, (a - i*b)

private def fallRest (p r : ℕ) (a b : ℤ) : ℤ :=
  ∏ i ∈ (range p).erase r, (a - i*b)

private lemma fallProd_factor {p r : ℕ} (hr : r < p) (a b : ℤ) :
    fallProd p a b = (a - r*b) * fallRest p r a b := by
  exact (mul_prod_erase (range p) (fun i : ℕ => a - i*b) (mem_range.mpr hr)).symm

private lemma exists_residue {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    ∃ r : ℕ, r < p ∧ (p : ℤ) ∣ a - r*b := by
  let : Fact p.Prime := ⟨hp⟩
  have hb' : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  let x : ZMod p := (a : ZMod p) / (b : ZMod p)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hb').symm

private lemma fallProd_dvd {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    (p : ℤ) ∣ fallProd p a b := by
  obtain ⟨r, hr, hx⟩ := exists_residue hp a b hb
  rw [fallProd_factor hr]
  exact dvd_mul_of_dvd_left hx _

private lemma fallRest_unit {p r : ℕ} (hp : p.Prime) (hr : r < p)
    {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) (hx : (p : ℤ) ∣ a - r*b) :
    ¬ (p : ℤ) ∣ fallRest p r a b := by
  let : Fact p.Prime := ⟨hp⟩
  have hb' : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    sub_eq_zero] at hx
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [fallRest, Int.cast_prod, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  intro h
  have he : (i : ZMod p) = (r : ZMod p) :=
    mul_right_cancel₀ hb' ((sub_eq_zero.mp h).symm.trans hx)
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt hr] at this
  exact hne this

private lemma fallProd_lift {p : ℕ} (hp : p.Prime) {a c b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (h0 : (p : ℤ) ∣ a-c)
    (hprod : (p : ℤ)^2 ∣ fallProd p a b - fallProd p c b) :
    (p : ℤ)^2 ∣ a-c := by
  obtain ⟨r, hr, hc⟩ := exists_residue hp c b hb
  have hd : (p : ℤ) ∣ fallRest p r a b - fallRest p r c b := by
    have hx : (a : ZMod p) = (c : ZMod p) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at h0
      exact h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [fallRest, Int.cast_sub, Int.cast_prod, Int.cast_mul, hx, sub_self]
  have ha : (p : ℤ) ∣ a-r*b := by
    simpa only [sub_add_sub_cancel] using dvd_add h0 hc
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 2
    (fallRest_unit hp hr hb ha)
  have ht : (p : ℤ)^2 ∣ (c-r*b) * (fallRest p r a b - fallRest p r c b) := by
    rw [pow_two]
    exact mul_dvd_mul hc hd
  rw [fallProd_factor hr, fallProd_factor hr] at hprod
  convert dvd_sub hprod ht using 1
  ring

private lemma fallProd_rat (k : ℕ) (α : ℚ) :
    fallProd k α.num α.den * (Ring.choose α k).den =
      (α.den : ℤ)^k * (k.factorial : ℤ) * (Ring.choose α k).num := by
  have h : (fallProd k α.num α.den : ℚ) =
      (α.den : ℚ)^k * (k.factorial : ℚ) * Ring.choose α k := by
    rw [mul_assoc, factorial_mul_choose_prod]
    calc
      _ = ∏ j ∈ range k, ((α.den : ℚ) * (α - j)) := by
        simp only [fallProd, Int.cast_prod, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        refine prod_congr rfl ?_
        intro i _
        rw [mul_sub, Rat.den_mul_eq_num, mul_comm (α.den : ℚ)]
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range]
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  rw [h, mul_assoc, Rat.mul_den_eq_num]

private lemma fallProd_int (p : ℕ) (l b : ℤ) :
    fallProd p (l*b) b = b^p * (p.factorial : ℤ) * Ring.choose l p := by
  rw [mul_assoc, factorial_mul_choose_prod]
  calc
    _ = ∏ i ∈ range p, b * (l - (i : ℤ)) := by
      refine prod_congr rfl ?_
      intro i _
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

/-- Rational binomial coefficients at a p-integral input are p-integral
at the index p. -/
theorem binom_p_den {p : ℕ} (hp : p.Prime) {α : ℚ} (hα : ¬ p ∣ α.den) :
    ¬ p ∣ (Ring.choose α p).den := by
  have hb : ¬ (p : ℤ) ∣ (α.den : ℤ) := mt Int.natCast_dvd_natCast.mp hα
  obtain ⟨z, hz⟩ := fallProd_dvd hp α.num α.den hb
  have hf : p.factorial = p * (p-1).factorial := by
    simpa only [Nat.sub_add_cancel hp.pos] using Nat.factorial_succ (p-1)
  have he := fallProd_rat p α
  rw [hz, hf, Nat.cast_mul] at he
  have hdet : z * (Ring.choose α p).den =
      (α.den : ℤ)^p * ((p-1).factorial : ℤ) * (Ring.choose α p).num := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination he
  have hd : ((Ring.choose α p).den : ℤ) ∣ (α.den : ℤ)^p * ((p-1).factorial : ℤ) := by
    apply (Rat.isCoprime_num_den _).symm.dvd_of_dvd_mul_right
    rw [← hdet]
    exact dvd_mul_left _ _
  intro hdvd
  have he' := dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd he' with h | h
  · exact hb ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
  · exact (Nat.not_le.mpr (Nat.sub_lt hp.pos Nat.one_pos))
      (hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp h))

/-- First and p-th binomial digits distinguish residue classes modulo p².
The integer l is allowed to be negative. -/
theorem binom_p_lift_int {p : ℕ} (hp : p.Prime) {α : ℚ} {l : ℤ}
    (hα : ¬ p ∣ α.den)
    (h0 : (p : ℤ) ∣ l * α.den - α.num)
    (h1 : (p : ℤ) ∣ Ring.choose l p * (Ring.choose α p).den - (Ring.choose α p).num) :
    (p : ℤ)^2 ∣ l * α.den - α.num := by
  have hb : ¬ (p : ℤ) ∣ (α.den : ℤ) := mt Int.natCast_dvd_natCast.mp hα
  apply fallProd_lift hp hb h0
  have hden : ¬ (p : ℤ) ∣ ((Ring.choose α p).den : ℤ) :=
    mt Int.natCast_dvd_natCast.mp (binom_p_den hp hα)
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 2 hden
  rw [sub_mul, fallProd_rat, fallProd_int]
  have hf : (p : ℤ) ∣ (p.factorial : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hp.dvd_factorial.mpr le_rfl)
  have hprod := mul_dvd_mul hf h1
  rw [pow_two]
  convert dvd_mul_of_dvd_right hprod ((α.den : ℤ)^p) using 1
  ring

theorem binom_p_lift_nat {p : ℕ} (hp : p.Prime) {α : ℚ} {l : ℕ}
    (hα : ¬ p ∣ α.den)
    (h0 : (p : ℤ) ∣ (l : ℤ) * α.den - α.num)
    (h1 : (p : ℤ) ∣ (l.choose p : ℤ) * (Ring.choose α p).den - (Ring.choose α p).num) :
    (p : ℤ)^2 ∣ (l : ℤ) * α.den - α.num := by
  apply binom_p_lift_int hp hα h0
  rw [Ring.choose_natCast]
  exact h1

end Ruzsa

