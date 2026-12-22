module

public import Ruzsa.PeakDefs

@[expose] public section

/-! The bounded binomial rows generate a module stable under the two digit operators.
No localization or infinite operator series are needed. -/
noncomputable section
namespace Ruzsa
open Finset

private theorem peak_nonzero_iff (p : ℕ) (b : Polynomial ℤ) :
    (∃ h, ¬(p : ℤ) ∣ b.coeff h) ↔
      b.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  constructor
  · rintro ⟨h, hh⟩ he
    apply hh
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun a : Polynomial (ZMod p) => a.coeff h) he
  · intro he
    by_contra! hall
    apply he
    ext h
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b.coeff h) p).mpr (hall h)

private theorem peak_nonzero_mul {p : ℕ} [Fact p.Prime] {a b : Polynomial ℤ}
    (ha : ∃ h, ¬(p : ℤ) ∣ a.coeff h) (hb : ∃ h, ¬(p : ℤ) ∣ b.coeff h) :
    ∃ h, ¬(p : ℤ) ∣ (a*b).coeff h := by
  rw [peak_nonzero_iff, Polynomial.map_mul]
  exact mul_ne_zero ((peak_nonzero_iff p a).mp ha) ((peak_nonzero_iff p b).mp hb)

namespace PeakBase
variable {p r : ℕ} {B : Fin r → PowerSeries ℤ} {u v : PowerSeries ℤ}

theorem zero [Fact p.Prime] : PeakBase p B 0 := by
  refine ⟨1, (peak_nonzero_iff p 1).mpr (by simp), fun _ => 0, ?_⟩
  simp

theorem add [Fact p.Prime] (hu : PeakBase p B u) (hv : PeakBase p B v) :
    PeakBase p B (u+v) := by
  obtain ⟨b,hb,a,ha⟩ := hu
  obtain ⟨d,hd,c,hc⟩ := hv
  refine ⟨b*d, peak_nonzero_mul hb hd, fun i => a i*d + c i*b, ?_⟩
  calc
    _ = (b : PowerSeries ℤ)*u*d + (d : PowerSeries ℤ)*v*b := by
      rw [Polynomial.coe_mul]
      ring
    _ = _ := by
      rw [ha,hc,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul]
      ring

theorem mul_poly (hu : PeakBase p B u) (q : Polynomial ℤ) :
    PeakBase p B ((q : PowerSeries ℤ)*u) := by
  obtain ⟨b,hb,a,ha⟩ := hu
  refine ⟨b,hb,fun i => q*a i, ?_⟩
  rw [mul_left_comm, ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coe_mul,mul_assoc]

theorem mul_C (hu : PeakBase p B u) (c : ℤ) :
    PeakBase p B (PowerSeries.C c*u) := by
  simpa only [Polynomial.coe_C] using hu.mul_poly (Polynomial.C c)

theorem mul_X (hu : PeakBase p B u) :
    PeakBase p B (PowerSeries.X * u) := by
  simpa only [Polynomial.coe_X] using hu.mul_poly Polynomial.X

theorem neg (hu : PeakBase p B u) : PeakBase p B (-u) := by
  simpa using hu.mul_C (-1)

theorem sub [Fact p.Prime] (hu : PeakBase p B u) (hv : PeakBase p B v) :
    PeakBase p B (u-v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem sum [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, PeakBase p B (f i)) : PeakBase p B (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem cancel_poly [Fact p.Prime] {b : Polynomial ℤ}
    (hb : ∃ h, ¬(p : ℤ) ∣ b.coeff h)
    (hu : PeakBase p B ((b : PowerSeries ℤ)*u)) : PeakBase p B u := by
  obtain ⟨d,hd,a,ha⟩ := hu
  exact ⟨d*b, peak_nonzero_mul hd hb, a, by rw [Polynomial.coe_mul,mul_assoc,ha]⟩

end PeakBase

private theorem peak_bop_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ) (j : ℕ) :
    bop j (∑ i ∈ s, f i) = ∑ i ∈ s, bop j (f i) := by
  ext n
  simp only [coeff_bop,map_sum,Finset.mul_sum]

theorem peak_bop_mul (u v : PowerSeries ℤ) (j : ℕ) :
    bop j (u*v) = ∑ i ∈ Finset.range (j+1), bop i u * bop (j-i) v := by
  ext n
  rw [coeff_bop,PowerSeries.coeff_mul,map_sum,Finset.mul_sum]
  simp only [PowerSeries.coeff_mul,coeff_bop]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs : ij.1 + ij.2 = n := by simpa using hij
  subst n
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ij.1.choose a * ij.2.choose b) j]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem peak_bop_poly (q : Polynomial ℤ) (j : ℕ) :
    ∃ b : Polynomial ℤ, (b : PowerSeries ℤ) = bop j (q : PowerSeries ℤ) := by
  refine ⟨PowerSeries.trunc (q.natDegree + 1) (bop j q), ?_⟩
  ext n
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (show q.natDegree < n by omega)]


private theorem peak_bop_bop (g : PowerSeries ℤ) (i j : ℕ) :
    ∃ c : ℕ → ℤ, bop i (bop j g) =
      ∑ k ∈ Finset.range (i+j+1), PowerSeries.C (c k)*bop k g := by
  obtain ⟨c,hc⟩ := binomPoly_mul_newton i j
  refine ⟨c, ?_⟩
  ext n
  have hq := congrArg (fun q : Polynomial ℚ => q.eval (n:ℚ)) hc
  simp only [Polynomial.eval_mul,binomPoly_eval_nat,Polynomial.eval_finsetSum,
    Polynomial.eval_C] at hq
  have hz : (n.choose i : ℤ) * n.choose j =
      ∑ k ∈ Finset.range (i+j+1), c k * (n.choose k : ℤ) := by exact_mod_cast hq
  simp only [map_sum,PowerSeries.coeff_C_mul,coeff_bop]
  rw [← mul_assoc,hz,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem peak_bop_poly_mul {p r : ℕ} [Fact p.Prime]
    {B : Fin r → PowerSeries ℤ} (q : Polynomial ℤ) (u : PowerSeries ℤ)
    (j : ℕ) (h : ∀ l ≤ j, PeakBase p B (bop l u)) :
    PeakBase p B (bop j ((q : PowerSeries ℤ)*u)) := by
  rw [peak_bop_mul]
  apply PeakBase.sum
  intro i _
  obtain ⟨b,hb⟩ := peak_bop_poly q i
  rw [← hb]
  exact (h _ (Nat.sub_le _ _)).mul_poly _

namespace PeakBase

/-- Closure under every order up to p, using only the plateau identities. -/
theorem bop_le {p r K : ℕ} [Fact p.Prime]
    (g : PowerSeries ℤ) (k : Fin r → ℕ)
    (hk : ∀ i, k i ≤ K)
    (hbase : ∀ j ≤ K+p, PeakBase p (fun i => bop (k i) g) (bop j g))
    {u : PowerSeries ℤ} (hu : PeakBase p (fun i => bop (k i) g) u)
    (j : ℕ) (hj : j ≤ p) :
    PeakBase p (fun i => bop (k i) g) (bop j u) := by
  let B := fun i => bop (k i) g
  obtain ⟨b,hb,a,ha⟩ := hu
  have haux (i : Fin r) (l : ℕ) (hl : l ≤ p) :
      PeakBase p B (bop l (bop (k i) g)) := by
    obtain ⟨c,hc⟩ := peak_bop_bop g l (k i)
    rw [hc]
    apply PeakBase.sum
    intro z hz
    have := Finset.mem_range.mp hz
    have := hk i
    exact (hbase z (by omega)).mul_C _
  have hbu (j : ℕ) (hj : j ≤ p) : PeakBase p B (bop j ((b:PowerSeries ℤ)*u)) := by
    rw [ha,peak_bop_sum]
    apply PeakBase.sum
    intro i _
    exact peak_bop_poly_mul (a i) _ j (fun l hl => haux i l (hl.trans hj))
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    apply PeakBase.cancel_poly hb
    have H := hbu j hj
    rw [peak_bop_mul,Finset.sum_range_succ',bop_zero,Nat.sub_zero] at H
    have htail : PeakBase p B (∑ i ∈ Finset.range j,
        bop (i+1) (b : PowerSeries ℤ) * bop (j-(i+1)) u) := by
      apply PeakBase.sum
      intro i hi
      obtain ⟨q,hq⟩ := peak_bop_poly b (i+1)
      rw [← hq]
      have := Finset.mem_range.mp hi
      exact (ih (j-(i+1)) (by omega) (by omega)).mul_poly _
    simpa using H.sub htail

end PeakBase
end Ruzsa

