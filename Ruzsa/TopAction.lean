module

public import Ruzsa.TopTheta
public import Ruzsa.TopAdd

@[expose] public section

/-!
# Polynomial actions at the top degree

For an integral diagonal operator the top value changes by the same
polynomial evaluated on the leading matrix. We first clear a scalar
denominator in characteristic zero. No reduction of rational series
at a prime is involved.
-/

noncomputable section
namespace Ruzsa.EulerData
open Polynomial Matrix
variable {r p : ℕ} (S : EulerData r) [Fact p.Prime]

private theorem top_scaled (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v) (F : ℚ[X]) :
    ∃ (d : ℤ) (w : PowerSeries ℤ), d ≠ 0 ∧
      S.Top p w ((d : ℚ) • (v ᵥ* aeval S.A F)) ∧
      ∀ n : ℕ, ((PowerSeries.coeff n w : ℤ) : ℚ) =
        d * F.eval (n : ℚ) * ((PowerSeries.coeff n u : ℤ) : ℚ) := by
  induction F using Polynomial.induction_on with
  | C a =>
    refine ⟨a.den, (a.num : PowerSeries ℤ) * u, by exact_mod_cast a.den_ne_zero, ?_, ?_⟩
    · rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul,
        Matrix.vecMul_one, smul_smul, Int.cast_natCast, mul_comm (a.den : ℚ) a, Rat.mul_den_eq_num]
      exact S.top_const_mul a.num hu
    · intro n
      rw [PowerSeries.coeff_intCast_mul, Int.cast_mul, eval_C, Int.cast_natCast,
        mul_comm (a.den : ℚ) a, Rat.mul_den_eq_num]
      simp
  | add f g ihf ihg =>
    obtain ⟨a,y,ha,hy,hcy⟩ := ihf
    obtain ⟨b,z,hb,hz,hcz⟩ := ihg
    refine ⟨a*b,(b : PowerSeries ℤ)*y + (a : PowerSeries ℤ)*z,mul_ne_zero ha hb,?_,?_⟩
    · rw [map_add, Matrix.vecMul_add, smul_add, Int.cast_mul]
      have h := S.top_add (S.top_const_mul b hy) (S.top_const_mul a hz)
      simpa only [smul_smul, mul_comm (b : ℚ) (a : ℚ)] using h
    · intro n
      simp only [map_add, PowerSeries.coeff_intCast_mul, Int.cast_add, Int.cast_mul,
        Int.cast_id, hcy, hcz, eval_add]
      ring
  | monomial k a ih =>
    obtain ⟨d,w,hd,hw,he⟩ := ih
    refine ⟨d, theta w, hd, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← Matrix.vecMul_vecMul,
        ← Matrix.smul_vecMul]
      exact S.top_theta hr hq hw
    · intro n
      simp only [coeff_theta, Int.cast_mul, Int.cast_natCast, he, pow_succ,
        eval_mul, eval_X]
      ring

theorem top_peakDiag (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v)
    (F : ℚ[X]) (hF : PeakIntegral F) :
    S.Top p (peakDiag F u) (v ᵥ* aeval S.A F) := by
  obtain ⟨d,w,hd,hw,he⟩ := S.top_scaled hr hq hu F
  apply S.top_remove d hd
  have h : w = (d : PowerSeries ℤ) * peakDiag F u := by
    apply PowerSeries.ext
    intro n
    obtain ⟨c,hc⟩ := hF n
    apply Int.cast_injective (α := ℚ)
    rw [he, hc, PowerSeries.coeff_intCast_mul, coeff_peakDiag, hc, Rat.num_intCast]
    simp only [Int.cast_mul, Int.cast_id, mul_assoc]
  rw [← h]
  exact hw

theorem top_bop (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v) (j : ℕ) :
    S.Top p (bop j u) (v ᵥ* aeval S.A (binomPoly j)) := by
  have h : peakDiag (binomPoly j) u = bop j u := by
    ext n
    simp
  rw [← h]
  apply S.top_peakDiag hr hq hu
  intro n
  exact ⟨n.choose j, by simp⟩

theorem peakTop_action (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    (F : ℚ[X]) (hF : PeakIntegral F) (hA : Polynomial.aeval S.A F = 0)
    (u : PowerSeries ℤ) (hu : PeakTop p S.Y u) :
    PeakTop p S.Y (PowerSeries.X * peakDiag F u) := by
  obtain ⟨c,q,hc,hqp,P,hP,he⟩ := hu
  let v : Fin r → ℚ := fun i => ((P i).coeff q.natDegree : ℚ) / (c * (q.leadingCoeff : ℚ))
  have hv : S.Top p u v := by
    refine ⟨c,q,hc,hqp,P,hP,he,?_⟩
    have hq0 : q.leadingCoeff ≠ 0 := by
      intro h
      exact hqp (h.symm ▸ dvd_zero _)
    have hn : (c : ℚ) * q.leadingCoeff ≠ 0 := by exact_mod_cast mul_ne_zero hc hq0
    intro i
    exact (mul_div_cancel₀ _ hn).symm
  apply S.top_shift
  simpa only [hA, Matrix.vecMul_zero] using S.top_peakDiag hr hq hv F hF

end Ruzsa.EulerData

