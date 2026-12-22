module

public import Ruzsa.PeakAction

@[expose] public section

/-!
# A degree obstruction using two certificates

Any polynomial filter annihilating the fixed rational matrix can be
followed by a shift without losing the characteristic-zero certificate.
The plateau controls the second certificate. Choosing a largest surviving
index makes it impossible to separate that index from every local exponent.
-/
noncomputable section
namespace Ruzsa
open Polynomial

/-- A nonzero coefficient modulo p admits a last surviving index. -/
theorem exists_peakAt {p n : ℕ} {g : PowerSeries ℤ}
    (hg : ∀ i ≥ p, (p:ℤ) ∣ PowerSeries.coeff i g)
    (hn : ¬ (p:ℤ) ∣ PowerSeries.coeff n g) :
    ∃ m : ℕ, n ≤ m ∧ PeakAt p m g := by
  let P := fun i => ¬ (p:ℤ) ∣ PowerSeries.coeff i g
  have hn' : n ≤ p := le_of_not_ge fun h => hn (hg n h)
  refine ⟨Nat.findGreatest P p, Nat.le_findGreatest hn' hn,
          Nat.findGreatest_spec (P:=P) hn' hn, ?_⟩
  intro j hj
  by_cases h : j ≤ p
  · exact not_not.mp (Nat.findGreatest_is_greatest (P := P) hj h)
  · exact hg j (le_of_not_ge h)

theorem peak_obstruction {p r K N s : ℕ} [Fact p.Prime]
    (g : PowerSeries ℤ) (Y : Fin r → PowerSeries ℤ)
    (k : Fin r → ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (α : Fin s → ℚ)
    (hα : Polynomial.aeval A (∏ i, (X - C (α i))) = 0)
    (hden : ∀ i, ¬p ∣ (α i).den)
    (hk : ∀ i, k i ≤ K)
    (hplatform : ∀ j ≤ K+p, PeakBase p (fun i => bop (k i) g) (bop j g))
    (htop : ∀ F, PeakIntegral F → Polynomial.aeval A F = 0 →
      ∀ u, PeakTop p Y u → PeakTop p Y (PowerSeries.X * peakDiag F u))
    (hg : PeakTop p Y g)
    (hbound : ∀ m u, PeakAt p m u → PeakTop p Y u →
        PeakBase p (fun i => bop (k i) g) u → m ≤ N)
    {n : ℕ} (hn : PeakAt p n g) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ N ∧
      ∃ i, (p:ℤ)^2 ∣ (m:ℤ)*(α i).den - (α i).num := by
  classical
  let B := fun i => bop (k i) g
  let P := fun m => ∃ u, PeakAt p m u ∧ PeakTop p Y u ∧ PeakBase p B u
  have hle (i : ℕ) (hi : P i) : i ≤ N := by
    obtain ⟨u,hu,htu,hbu⟩ := hi
    exact hbound i u hu htu hbu
  have hstart : P n := by
    refine ⟨g,hn,hg,?_⟩
    simpa only [bop_zero] using hplatform 0 (Nat.zero_le _)
  let m := Nat.findGreatest P N
  have hm : P m := Nat.findGreatest_spec (hle n hstart) hstart
  have hmmax (l : ℕ) (hml : m < l) : ¬ P l := fun hl =>
    Nat.findGreatest_is_greatest (P := P) hml (hle l hl) hl
  refine ⟨m,Nat.le_findGreatest (hle n hstart) hstart,hle m hm,?_⟩
  by_contra! hmiss
  have hstable (u) (hu : PeakBase p B u) (j : ℕ) (hj : j ≤ p) :
      PeakBase p B (bop j u) :=
    PeakBase.bop_le g k hk hplatform hu j hj
  obtain ⟨F,hdiv,hint,hF,haction⟩ := peak_separating_filter hstable α hden hmiss
  have hvanish : Polynomial.aeval A F = 0 := by
    obtain ⟨G,rfl⟩ := hdiv
    rw [map_mul,hα,zero_mul]
  obtain ⟨u,hu,htu,hbu⟩ := hm
  exact hmmax (m+1) (Nat.lt_succ_self m) ⟨PowerSeries.X * peakDiag F u,
    (hu.filter hF).mul_X, htop F hint hvanish u htu, (haction u hbu).mul_X⟩

theorem peak_small_of_dvd {p m N d : ℕ} (α : ℚ)
    (hnum : α.num.natAbs ≤ d) (hden : α.den ≤ d)
    (hm : m ≤ N) (hlarge : N*d+d < p^2)
    (h : (p:ℤ)^2 ∣ (m:ℤ)*α.den-α.num) : m ≤ d := by
  have hz : ((m:ℤ)*α.den - α.num).natAbs < p^2 := by
    refine (Int.natAbs_sub_le _ _).trans_lt ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.add_le_add (Nat.mul_le_mul hm hden) hnum).trans_lt hlarge
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  have hzero : (m:ℤ)*α.den-α.num = 0 := by
    by_contra hne
    exact (Nat.not_le_of_lt hz) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd)
  have hmn := congrArg Int.natAbs (sub_eq_zero.mp hzero)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hmn
  exact (Nat.le_mul_of_pos_right m α.den_pos).trans (hmn.le.trans hnum)

theorem peak_vanish {p r K N s d : ℕ} [hp : Fact p.Prime]
    (g : PowerSeries ℤ) (Y : Fin r → PowerSeries ℤ)
    (k : Fin r → ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (α : Fin s → ℚ)
    (hα : Polynomial.aeval A (∏ i, (X - C (α i))) = 0)
    (hnum : ∀ i, (α i).num.natAbs ≤ d) (hden : ∀ i, (α i).den ≤ d)
    (hd : d < p) (hlarge : N*d+d < p^2)
    (hk : ∀ i, k i ≤ K)
    (hplatform : ∀ j ≤ K+p, PeakBase p (fun i => bop (k i) g) (bop j g))
    (htop : ∀ F, PeakIntegral F → Polynomial.aeval A F = 0 →
      ∀ u, PeakTop p Y u → PeakTop p Y (PowerSeries.X * peakDiag F u))
    (hg : PeakTop p Y g)
    (hbound : ∀ m u, PeakAt p m u → PeakTop p Y u →
        PeakBase p (fun i => bop (k i) g) u → m ≤ N)
    (hcong : ∀ i ≥ p, (p:ℤ) ∣ PowerSeries.coeff i g) :
    ∀ n > d, (p:ℤ) ∣ PowerSeries.coeff n g := by
  intro n hn
  by_contra hne
  have hden' (i) : ¬p ∣ (α i).den := fun h =>
    (Nat.not_le_of_lt ((hden i).trans_lt hd)) (Nat.le_of_dvd (α i).den_pos h)
  obtain ⟨l,hnl,hl⟩ := exists_peakAt hcong hne
  obtain ⟨m,hlm,hmN,i,hmi⟩ :=
    peak_obstruction g Y k A α hα hden' hk hplatform htop hg hbound hl
  exact (Nat.not_le_of_lt hn) (hnl.trans (hlm.trans
    (peak_small_of_dvd _ (hnum i) (hden i) hmN hlarge hmi)))

theorem tail_zero_of_arbitrarily_large_divisors {d : ℕ} {g : PowerSeries ℤ}
    (h : ∀ B : ℕ, ∃ p > B, ∀ n > d, (p:ℤ) ∣ PowerSeries.coeff n g) :
    ∀ n > d, PowerSeries.coeff n g = 0 := by
  intro n hn
  obtain ⟨p,hp,hdiv⟩ := h (PowerSeries.coeff n g).natAbs
  by_contra hne
  exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    (by simpa using Int.natAbs_dvd_natAbs.mpr (hdiv n hn)))

end Ruzsa

