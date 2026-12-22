module

public import Mathlib
public import Ruzsa.Binomial
public import Ruzsa.VandermondeAux

@[expose] public section

/-!
# Rational annihilators from simultaneous binomial denominators

The determinant is formed over ℚ[X]. Its value at a rational matrix is
an integral matrix whose entries have absolute value less than one.
This gives an annihilator splitting into linear factors over ℚ.
-/

noncomputable section
open Polynomial Finset

namespace Ruzsa
namespace Vander

variable {r n : ℕ}

def facProd (n : ℕ) := ∏ j ∈ range n, j.factorial

lemma pow_le_fac (n : ℕ) : ((n : ℝ) / 3)^n ≤ n.factorial := by
  have h : Real.exp (n : ℝ) ≤ 3^n := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    simpa only [← Real.exp_natCast_mul, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos _).le he n
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn := (Real.pow_div_factorial_le_exp n (by positivity) n).trans h
  rw [div_pow, div_le_iff₀ (by positivity : (0:ℝ) < 3^n), mul_comm]
  exact (div_le_iff₀ hf).mp hn

lemma fac_pair (n j : ℕ) (hn : 2 ≤ n) (hj : j < n) :
    ((n : ℝ) / 12)^(n-1) ≤ (j.factorial : ℝ) * (n-1-j).factorial := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (n : ℝ)/12 ≤ ((n-1 : ℕ):ℝ)/3/2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  refine (pow_le_pow_left₀ (by positivity) hp (n-1)).trans ?_
  rw [div_pow, div_le_iff₀ (by positivity : (0:ℝ) < 2^(n-1))]
  apply (pow_le_fac (n-1)).trans
  have hnat : (n-1).factorial ≤ j.factorial * (n-1-j).factorial * 2^(n-1) := by
    calc
      _ = (n-1).choose j * j.factorial * (n-1-j).factorial :=
        (Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n-1)).symm
      _ = j.factorial * (n-1-j).factorial * (n-1).choose j := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  exact_mod_cast hnat

lemma facProd_lower (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ)/12)^(pairs n).card ≤ (facProd n : ℝ) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, twice_card_pairs, Nat.mul_comm n, pow_mul, pow_two, facProd, Nat.cast_prod]
  have h := Finset.prod_le_prod₀ (s := range n)
    (f := fun _ => ((n : ℝ)/12)^(n-1))
    (g := fun j => (j.factorial : ℝ) * (n-1-j).factorial)
    (fun _ _ => by positivity) (fun j hj => fac_pair n j hn (mem_range.mp hj))
  rw [prod_const, card_range, prod_mul_distrib, prod_range_reflect (fun j => (j.factorial : ℝ))]
    at h
  exact h

lemma scaled_comp (A : Mat r) (D h : ℕ)
    (hd : ∀ j : ℕ, j ≤ n → ∀ i k, ∃ z : ℤ,
       (D : ℚ) * aeval A (binomPoly j) i k = z) (a b : Fin n) :
    (D : ℚ[X]) * (binomPoly b.val).comp (grid h a) ∈ intAt A := by
  obtain ⟨c, hc⟩ := binomPoly_affine_newton (a.val % h) (a.val / h) b.val
  rw [grid, hc, Finset.mul_sum]
  apply (intAt A).sum_mem
  intro i hi
  rw [mul_left_comm, C_eq_intCast]
  apply (intAt A).mul_mem (intCast_mem _ _)
  rw [mem_intAt_iff]
  intro j k
  rw [nat_mul_apply]
  exact hd i (by have := mem_range.mp hi; omega) j k

def binomEval (v : Fin n → ℚ[X]) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j => (binomPoly j.val).comp (v i)

lemma vander_identity (v : Fin n → ℚ[X]) :
    (Matrix.vandermonde v).det = (facProd n : ℚ[X]) * (binomEval v).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun j => descPochhammer ℚ[X] j.val)
    (fun j => descPochhammer_natDegree _ _) (fun j => monic_descPochhammer _ _)]
  have hm (i j : Fin n) :
      (descPochhammer ℚ[X] j.val).eval (v i) =
        (j.val.factorial : ℚ[X]) * (binomPoly j.val).comp (v i) := by
    have hc := congrArg (fun p : ℚ[X] => p.comp (v i)) (factorial_mul_binomPoly j.val)
    rw [descPochhammer_eval_eq_prod_range]
    simpa only [Polynomial.mul_comp, Polynomial.prod_comp, sub_comp, X_comp, natCast_comp] using hc.symm
  rw [show (Matrix.of (fun i j : Fin n => (descPochhammer ℚ[X] j.val).eval (v i))) =
       (Matrix.of fun i j : Fin n => (j.val.factorial : ℚ[X]) * binomEval v i j)
       from Matrix.ext fun i j => hm i j, Matrix.det_mul_row]
  rw [facProd, ← Fin.prod_univ_eq_prod_range, Nat.cast_prod]

lemma scaled_integral (A : Mat r) (D h : ℕ)
    (hd : ∀ j : ℕ, j ≤ n → ∀ i k, ∃ z : ℤ,
       (D : ℚ) * aeval A (binomPoly j) i k = z) :
    (((D^n : ℕ) : ℚ[X]) * (binomEval (grid h : Fin n → ℚ[X])).det) ∈ intAt A := by
  have hdet := Matrix.det_smul (binomEval (grid h : Fin n → ℚ[X])) (D : ℚ[X])
  rw [Fintype.card_fin, ← Nat.cast_pow] at hdet
  rw [← hdet]
  exact det_mem_intAt _ _ (fun i j => scaled_comp A D h hd i j)

/-- The determinant upper bound is smaller than the factorial scale once
the number R of slopes is fixed sufficiently large. -/
lemma strict_bound (C : ℝ) (D R h n : ℕ) (hr : ℕ)
    (hR : 48 * (max 1 (Real.exp C))^4 * hr < (R : ℝ))
    (hh : 0 < h) (hn : 2 ≤ n) (heq : n = R*h)
    (hD : (D : ℝ) ≤ Real.exp (C * n)) :
    (D:ℝ)^n * ((hr:ℝ)*(4*h))^(pairs n).card < (facProd n : ℝ) := by
  let K := max 1 (Real.exp C)
  have hk : 1 ≤ K := le_max_left _ _
  have hk0 : 0 ≤ K := le_trans zero_le_one hk
  have hdk : (D:ℝ) ≤ K^n := by
    rw [mul_comm, Real.exp_natCast_mul] at hD
    exact hD.trans (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n)
  have hcard : n*n ≤ 4*(pairs n).card := by
    have aux := Nat.mul_le_mul_left n (show n ≤ (n-1)*2 by omega)
    rw [← Nat.mul_assoc, ← twice_card_pairs] at aux
    omega
  have hcard0 : (pairs n).card ≠ 0 := by
    have : 0 < n*n := by positivity
    omega
  have hbase : K^4*((hr:ℝ)*(4*h)) < (n:ℝ)/12 := by
    rw [heq, Nat.cast_mul]
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    change 48 * K^4 * hr < (R:ℝ) at hR
    linarith [mul_lt_mul_of_pos_right hR hh']
  have hpow : (D:ℝ)^n ≤ (K^4)^(pairs n).card := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hdk n).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hk hcard
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (by positivity)) ?_
  rw [← mul_pow]
  exact (pow_lt_pow_left₀ hbase (by positivity) hcard0).trans_le (facProd_lower n hn)

lemma force_zero (A : Mat r) {D h R : ℕ} (hh : 0 < h)
    {B : ℝ} (hb : ∀ i j, |(A i j : ℝ)| ≤ B) (hr : (R : ℝ)*B ≤ h)
    (hsmall : (D:ℝ)^(R*h) * ((r:ℝ)*(4*h))^(pairs (R*h)).card < (facProd (R*h) : ℝ))
    (hD : ∀ j : ℕ, j ≤ R*h → ∀ i k, ∃ z : ℤ,
        (D : ℚ) * aeval A (binomPoly j) i k = z) :
    aeval A (((D^(R*h) : ℕ) : ℚ[X]) *
      (Matrix.vandermonde (grid h : Fin (R*h) → ℚ[X])).det) = 0 := by
  let n := R*h
  let v := (grid h : Fin n → ℚ[X])
  let P := ((D^n : ℕ) : ℚ[X]) * (binomEval v).det
  have hid : ((D^n : ℕ) : ℚ[X]) * (Matrix.vandermonde v).det =
      (facProd n : ℚ[X]) * P := by
    rw [vander_identity, mul_left_comm]
  change aeval A (((D^n : ℕ) : ℚ[X]) * (Matrix.vandermonde v).det) = 0
  rw [hid, map_mul]
  suffices he : aeval A P = 0 by rw [he, mul_zero]
  apply eq_zero_of_small _ _ (scaled_integral A D h hD)
  intro i j
  have hentry := congrArg (fun p : ℚ[X] => |(aeval A p i j : ℝ)|) hid
  simp only [nat_mul_apply, Rat.cast_mul, Rat.cast_natCast, abs_mul, Nat.abs_cast] at hentry
  rw [Nat.cast_pow] at hentry
  have hbound := bound_vandermonde A hb hh hr i j
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (facProd n) : (0:ℝ) ≤ _)
  rw [mul_one, ← hentry]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound
    (pow_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ _) n)) hsmall

end Vander

open Vander in
/-- An exponential common denominator for the divided binomial powers of a
fixed matrix gives a rational linear-factor annihilator. -/
theorem matrix_vandermonde_annihilator {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (C : ℝ)
    (h : ∀ L : ℕ, 1 ≤ L → ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp (C * L) ∧
      ∀ j : ℕ, j ≤ L → ∀ i k, ∃ z : ℤ,
        (D : ℚ) * (Polynomial.aeval A (binomPoly j)) i k = z) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ,
      Polynomial.aeval A (∏ i, (Polynomial.X - Polynomial.C (α i))) = 0 := by
  obtain ⟨B, hb⟩ := (Set.finite_range fun p : Fin r × Fin r => |(A p.1 p.2 : ℝ)|).bddAbove
  have hB (i j : Fin r) : |(A i j : ℝ)| ≤ B := hb ⟨(i,j), rfl⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (max (2:ℝ) (48 * (max 1 (Real.exp C))^4 * r))
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 ((R:ℝ)*B))
  have hR' : 2 ≤ R := by exact_mod_cast ((le_max_left _ _).trans hR.le)
  have hm' : 0 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have hN : 2 ≤ R*m := by simpa using Nat.mul_le_mul hR' (show 1 ≤ m from hm')
  obtain ⟨D, hD, hsize, hints⟩ := h (R*m) (by omega)
  have hs := strict_bound C D R m (R*m) r
    (lt_of_le_of_lt (le_max_right _ _) hR) hm' hN rfl hsize
  have hz := force_zero A hm' hB ((le_max_right _ _).trans hm.le) hs hints
  have hd : covered ((D^(R*m) : ℕ) : ℚ[X]) := by
    rw [← Polynomial.C_eq_natCast]
    apply covered_const
    positivity
  exact covered_annihilator A (covered_mul hd (covered_vandermonde m (R*m))) hz

end Ruzsa

