module

public import Ruzsa.PeakArithmetic
public import Ruzsa.ModTwo

@[expose] public section

/-! An integer-valued filter separates any natural index which fails
to match the given finite list of rationals modulo p². -/
noncomputable section
namespace Ruzsa
open Polynomial

private theorem peak_prime {p : ℕ} [h : Fact p.Prime] : Prime (p : ℤ) := by
  rw [Int.prime_iff_natAbs_prime]
  simpa using h.out

theorem PeakIntegral.mul {F G : ℚ[X]} (hf : PeakIntegral F) (hg : PeakIntegral G) :
    PeakIntegral (F * G) := by
  intro n
  obtain ⟨a,ha⟩ := hf n
  obtain ⟨b,hb⟩ := hg n
  exact ⟨a*b, by rw [eval_mul,ha,hb,Int.cast_mul]⟩

theorem peakDiag_mul {F G : ℚ[X]} (hf : PeakIntegral F) (hg : PeakIntegral G)
    (u : PowerSeries ℤ) :
    peakDiag (F*G) u = peakDiag F (peakDiag G u) := by
  ext n
  obtain ⟨a,ha⟩ := hf n
  obtain ⟨b,hb⟩ := hg n
  simp only [coeff_peakDiag,eval_mul,ha,hb,← Int.cast_mul,Rat.num_intCast,mul_assoc]

theorem PeakAt.filter {p m : ℕ} [Fact p.Prime] {u : PowerSeries ℤ}
    (hu : PeakAt p m u) {F : ℚ[X]} (hf : ¬(p : ℤ) ∣ (F.eval (m:ℚ)).num) :
    PeakAt p m (peakDiag F u) := by
  constructor
  · rw [coeff_peakDiag]
    exact peak_prime.not_dvd_mul hf hu.1
  · intro j hj
    rw [coeff_peakDiag]
    exact dvd_mul_of_dvd_right (hu.2 j hj) _

theorem PeakAt.mul_X {p m : ℕ} {u : PowerSeries ℤ} (hu : PeakAt p m u) :
    PeakAt p (m+1) (PowerSeries.X * u) := by
  constructor
  · rw [PowerSeries.coeff_succ_X_mul]
    exact hu.1
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [PowerSeries.coeff_succ_X_mul]
      exact hu.2 i (by omega)

private def peakFactor (α : ℚ) (j : ℕ) : ℚ[X] :=
  C ((Ring.choose α j).den : ℚ) * binomPoly j - C ((Ring.choose α j).num : ℚ)

private theorem peakFactor_eval (α : ℚ) (j n : ℕ) :
    (peakFactor α j).eval (n:ℚ) =
      (((n.choose j : ℤ)*(Ring.choose α j).den - (Ring.choose α j).num : ℤ):ℚ) := by
  simp [peakFactor,mul_comm]

private theorem peakFactor_dvd (α : ℚ) (j : ℕ) :
    X - C α ∣ peakFactor α j := by
  rw [Polynomial.dvd_iff_isRoot]
  unfold IsRoot peakFactor
  rw [eval_sub,eval_mul,eval_C,eval_C,binomPoly_eval,Rat.den_mul_eq_num,sub_self]

private theorem peakFactor_action (α : ℚ) (j : ℕ) (u : PowerSeries ℤ) :
    peakDiag (peakFactor α j) u =
        PowerSeries.C ((Ring.choose α j).den : ℤ) * bop j u -
        PowerSeries.C (Ring.choose α j).num * u := by
  ext n
  rw [coeff_peakDiag,peakFactor_eval,Rat.num_intCast,map_sub,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_bop]
  ring

/-- Each permitted filter is integral on naturals, survives at m, and preserves
the finite set of binomial generators after clearing a p-primitive denominator. -/
private def peakFilter {r : ℕ} (p m : ℕ) (B : Fin r → PowerSeries ℤ) (F : ℚ[X]) : Prop :=
  PeakIntegral F ∧ (¬(p : ℤ) ∣ (F.eval (m:ℚ)).num) ∧
    ∀ u, PeakBase p B u → PeakBase p B (peakDiag F u)

private theorem peakFilter_one {r p m : ℕ} [Fact p.Prime]
    {B : Fin r → PowerSeries ℤ} : peakFilter p m B 1 := by
  refine ⟨fun n => ⟨1,by simp⟩, ?_, ?_⟩
  · simpa using (peak_prime (p := p)).not_dvd_one
  · intro u hu
    have h : peakDiag 1 u = u := by ext; simp
    rwa [h]

private theorem peakFilter_mul {r p m : ℕ} [Fact p.Prime] {B : Fin r → PowerSeries ℤ}
    (F G : ℚ[X]) (hF : peakFilter p m B F) (hG : peakFilter p m B G) :
    peakFilter p m B (F*G) := by
  refine ⟨hF.1.mul hG.1, ?_, ?_⟩
  · obtain ⟨a,ha⟩ := hF.1 m
    obtain ⟨b,hb⟩ := hG.1 m
    rw [eval_mul,ha,hb,← Int.cast_mul,Rat.num_intCast]
    apply peak_prime.not_dvd_mul
    · simpa only [ha,Rat.num_intCast] using hF.2.1
    · simpa only [hb,Rat.num_intCast] using hG.2.1
  · intro u hu
    rw [peakDiag_mul hF.1 hG.1]
    exact hF.2.2 _ (hG.2.2 _ hu)

private theorem peakFilter_factor {r p m : ℕ} [hp : Fact p.Prime]
    {B : Fin r → PowerSeries ℤ}
    (hstable : ∀ u, PeakBase p B u → ∀ j ≤ p, PeakBase p B (bop j u))
    (α : ℚ) (hden : ¬p ∣ α.den)
    (hmiss : ¬(p : ℤ)^2 ∣ (m:ℤ)*α.den - α.num) :
    ∃ F : ℚ[X], X-C α ∣ F ∧ peakFilter p m B F := by
  have hsel : ∃ j ≤ p,
      ¬(p : ℤ) ∣ (m.choose j : ℤ)*(Ring.choose α j).den - (Ring.choose α j).num := by
    by_cases h0 : (p : ℤ) ∣ (m:ℤ)*α.den - α.num
    · exact ⟨p, le_rfl, fun h1 => hmiss (binom_p_lift_nat hp.out hden h0 h1)⟩
    · exact ⟨1,hp.out.one_lt.le,by simpa [Ring.choose_one_right] using h0⟩
  obtain ⟨j,hj,hmissj⟩ := hsel
  refine ⟨peakFactor α j,peakFactor_dvd α j,fun n => ⟨_,peakFactor_eval α j n⟩,?_,?_⟩
  · rwa [peakFactor_eval,Rat.num_intCast]
  · intro u hu
    rw [peakFactor_action]
    exact ((hstable u hu j hj).mul_C _).sub (hu.mul_C _)

theorem peak_separating_filter {r p m s : ℕ} [Fact p.Prime]
    {B : Fin r → PowerSeries ℤ}
    (hstable : ∀ u, PeakBase p B u → ∀ j ≤ p, PeakBase p B (bop j u))
    (α : Fin s → ℚ) (hden : ∀ i, ¬ p ∣ (α i).den)
    (hmiss : ∀ i, ¬(p : ℤ)^2 ∣ (m:ℤ)*(α i).den - (α i).num) :
    ∃ F : ℚ[X], (∏ i, (X - C (α i))) ∣ F ∧ PeakIntegral F ∧
      (¬ (p : ℤ) ∣ (F.eval (m:ℚ)).num) ∧
      ∀ u, PeakBase p B u → PeakBase p B (peakDiag F u) := by
  choose F hdiv hfilter using fun i => peakFilter_factor hstable (α i) (hden i) (hmiss i)
  refine ⟨∏ i, F i, Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hdiv i), ?_⟩
  exact Finset.prod_induction F (peakFilter p m B) peakFilter_mul peakFilter_one
    (fun i _ => hfilter i)

end Ruzsa

