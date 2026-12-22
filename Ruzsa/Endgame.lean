module

public import Ruzsa.Bounds
public import Ruzsa.Initial
public import Ruzsa.PrimeGood
public import Ruzsa.Peak
public import Ruzsa.Pivot

@[expose] public section

/-! Extract the index cutoff from a split annihilator and a common row bound. -/
noncomputable section
namespace Ruzsa.EulerData
open Polynomial

private theorem endgame_bound {s : ℕ} (α : Fin s → ℚ) :
    ∃ D : ℕ, (∀ i, (α i).num.natAbs ≤ D) ∧ ∀ i, (α i).den ≤ D := by
  let w := fun i => (α i).num.natAbs + (α i).den
  have h (i : Fin s) : w i ≤ ∑ j, w j :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨∑ i, w i, fun i => (Nat.le_add_right _ _).trans (h i),
    fun i => (Nat.le_add_left _ _).trans (h i)⟩

private theorem endgame_not_dvd {p : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hp : z.natAbs < p) : ¬ (p:ℤ) ∣ z := by
  intro hd
  have h : p ∣ z.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h)

variable {r : ℕ} (S : EulerData r)

/-- Vanishing of the Newton-transform tail under the algebraic hypotheses. -/
theorem tail_zero
    (hrb : S.RowBound)
    (hα : ∃ s : ℕ, ∃ α : Fin s → ℚ,
      Polynomial.aeval S.A (∏ i, (X - Polynomial.C (α i))) = 0)
    (hmod : ∀ p : ℕ, p.Prime → ∀ n ≥ p, (p:ℤ) ∣ PowerSeries.coeff n S.g)
    (htop : ∀ p : ℕ, p.Prime → ¬ (p:ℤ) ∣ S.Q.leadingCoeff →
      ∀ F, PeakIntegral F → Polynomial.aeval S.A F = 0 →
      ∀ u, PeakTop p S.Y u → PeakTop p S.Y (PowerSeries.X * peakDiag F u))
    (hg : ∀ p : ℕ, p.Prime → PeakTop p S.Y S.g) :
    ∃ D : ℕ, ∀ n ≥ D, PowerSeries.coeff n S.g = 0 := by
  obtain ⟨s,α,hα⟩ := hα
  obtain ⟨D,hnum,hden⟩ := endgame_bound α
  obtain ⟨C₀,hrows⟩ := hrb
  refine ⟨D+1, ?_⟩
  suffices htail : ∀ n > D, PowerSeries.coeff n S.g = 0 from
    fun n hn => htail n (by omega)
  apply tail_zero_of_arbitrarily_large_divisors
  intro B
  obtain ⟨L,hL,hpick⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    (good_prime_of_exp (C₀ : ℝ) r S.Q.natDegree D
      (B + r + D + S.Q.leadingCoeff.natAbs))).exists
  obtain ⟨d,hd,hsize,W,hW,hdeg⟩ := hrows L hL
  obtain ⟨p,hp,hcut,hpL,hlarge,hv⟩ := hpick d hsize
  let : Fact p.Prime := ⟨hp⟩
  have hq : ¬ (p:ℤ) ∣ S.Q.leadingCoeff :=
    endgame_not_dvd (Polynomial.leadingCoeff_ne_zero.mpr S.hQ) (by omega)
  have hinit := S.rows_initial hW (by omega)
  obtain ⟨t,ht,htL,k,hk,hdet,hplat⟩ :=
    platform_base p r L d S.Q W S.g S.Y (by omega) hd.ne' hq hv hinit hW
  have hkL (i) : k i ≤ L :=
    (hk i).trans ((Nat.mul_le_mul_right _ (Nat.le_succ t)).trans htL)
  rw [Nat.add_mul, Nat.one_mul] at hplat
  let H : ℤ[X] := Polynomial.C (d : ℤ) * S.Q ^ L
  have hH : H ≠ 0 ∧ H.natDegree ≤ L * S.Q.natDegree := by
    refine ⟨mul_ne_zero (C_ne_zero.mpr (Int.ofNat_ne_zero.mpr hd.ne')) (pow_ne_zero _ S.hQ),
      Polynomial.natDegree_mul_le.trans ?_⟩
    rw [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_pow]
  have hkg (j : Fin r) (i : ℕ) (hi : i ≥ p) :
      (p:ℤ) ∣ PowerSeries.coeff i (bop (k j) S.g) := by
    rw [coeff_bop]
    exact dvd_mul_of_dvd_right (hmod p hp i hi) _
  rw [Nat.mul_assoc (r+1) L] at hlarge
  refine ⟨p,by omega,peak_vanish S.g S.Y k S.A α hα hnum hden (by omega)
    hlarge hk hplat (htop p hp hq) (hg p hp) ?_ (hmod p hp)⟩
  intro m u hu htu hbu
  exact peak_bound p r _ m u S.Y (fun i => bop (k i) S.g)
    (fun i => W (k i)) H S.indep (fun i => hW (k i) (hkL i)) hdet
    (fun i j => hdeg (k i) (hkL i) j) hH hkg hu htu hbu

end Ruzsa.EulerData

