module

public import Ruzsa.Columns
public import Ruzsa.Dependent
public import Ruzsa.Clear
public import Ruzsa.Reduced
public import Ruzsa.RegularBound
public import Ruzsa.SumBound
public import Ruzsa.TopAction
public import Ruzsa.TopInitial
public import Ruzsa.Split
public import Ruzsa.Endgame
public import Ruzsa.Growth

@[expose] public section

/-!
# Ruzsa's congruence-preserving sequences conjecture

We work with the stronger prime-step hypothesis. The bridge from the
leading row bound to a split annihilator, then from the latter to a
polynomial sequence, uses only the modules imported above.

The strict growth condition uses the extended nonnegative real limsup.
This ensures that unbounded root sequences cannot meet the hypothesis.
-/

noncomputable section
open Polynomial Matrix Filter
open scoped ENNReal

namespace Ruzsa

namespace EulerData
variable {r : ℕ} (S : EulerData r)

/-- Both the differentiated row and its common-denominator representative
give the same value at infinity, by independence of the companion basis. -/
theorem split_of_rowBound (hreg : S.Regular) (hrb : S.RowBound) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ,
      aeval S.A (∏ i, (X - Polynomial.C (α i))) = 0 := by
  obtain ⟨p,hlarge,hp⟩ := Nat.exists_infinite_primes (S.Q.leadingCoeff.natAbs+1)
  let : Fact p.Prime := ⟨hp⟩
  have hQ0 : S.Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr S.hQ
  have hQ : (S.Q.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hQ0
  have hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff := by
    intro h
    have hh : p ∣ S.Q.leadingCoeff.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hQ0) hh)) hlarge
  obtain ⟨C,h⟩ := hrb
  apply S.split_of_first_row
  refine ⟨C, fun L hL => ?_⟩
  obtain ⟨d, hd, hsize, W, hw, hdeg⟩ := h L hL
  refine ⟨d, hd, hsize, fun k hk j => ?_⟩
  have h₁ := S.top_bop hreg hq (S.top_first p) k
  have h₂ := S.top_of_rows hq hd hw hdeg k hk
  have he := S.top_unique h₁ h₂
  rw [Matrix.single_vecMul, one_smul] at he
  have hentry : (aeval S.A (binomPoly k)) S.z j =
      ((W k j).coeff (L*S.Q.natDegree) : ℚ) /
        ((d : ℚ) * (S.Q.leadingCoeff : ℚ)^L) := congrFun he j
  refine ⟨(W k j).coeff (L*S.Q.natDegree), ?_⟩
  rw [hentry]
  exact mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero L hQ))

/-- A controlled system whose Newton coefficients die modulo each
prime from that prime on has a terminating sequence of coefficients. -/
theorem terminate (hc : Controlled S.g)
    (hm : ∀ p : ℕ, p.Prime → ∀ n ≥ p, (p:ℤ) ∣ PowerSeries.coeff n S.g) :
    ∃ D : ℕ, ∀ n ≥ D, PowerSeries.coeff n S.g = 0 := by
  have hb := S.sumBound_of_controlled hc
  have hr := S.regular_of_sumBound hb
  have hrows := S.rowBound_of_clear hr (S.common_dvd_raw hb)
  apply S.tail_zero hrows (S.split_of_rowBound hr hrows) hm
  · intro p hp hq
    let : Fact p.Prime := ⟨hp⟩
    exact S.peakTop_action hr hq
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨c,q,hc',hq,P,hP,he,-⟩ := S.top_first p
    exact ⟨c,q,hc',hq,P,hP,he⟩

end EulerData

theorem controlled_vanish (g : PowerSeries ℤ) (hc : Controlled g)
    (hm : ∀ p : ℕ, p.Prime → ∀ n ≥ p, (p:ℤ) ∣ PowerSeries.coeff n g) :
    ∃ D : ℕ, ∀ n ≥ D, PowerSeries.coeff n g = 0 := by
  by_cases hg : g = 0
  · exact ⟨0, fun n _ => by simp [hg]⟩
  obtain ⟨r,S,hS⟩ := system_of_controlled g hg hc (theta_short g)
  rw [← hS] at hc hm ⊢
  exact S.terminate hc hm

/-- The exponential-majorant form with only prime-step congruences. -/
theorem primary_exp (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (B t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  have h := controlled_of_primary a B t ht ht1 ha hg
  apply polynomial_of_eventually_newton_zero
  have hm : ∀ p : ℕ, p.Prime → ∀ n ≥ p,
      (p : ℤ) ∣ PowerSeries.coeff n (PowerSeries.mk (newton a)) := by
    intro p hp n hn
    rw [PowerSeries.coeff_mk]
    exact prime_dvd_newton a ha hp hn
  simpa only [PowerSeries.coeff_mk] using controlled_vanish _ h hm

/-- Delaygue–Rivoal, Conjecture 2 (primary pseudo-polynomials).
The conclusion is for every nonnegative index. -/
theorem primary_pseudo_polynomial (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  obtain ⟨B,t,ht,ht1,h⟩ := growth_of_limsup a hg
  exact primary_exp a ha B t ht ht1 h

/-- Ruzsa's original conjecture for congruence-preserving sequences. -/
theorem ruzsa_conjecture (a : ℕ → ℤ)
    (ha : ∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n)
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) :=
  primary_pseudo_polynomial a (primary_of_congruence a ha) hg

end Ruzsa

