module

public import Ruzsa.Basic
public import Ruzsa.Binomial

@[expose] public section

/-! Certificates for the largest index surviving modulo a prime. -/
noncomputable section
namespace Ruzsa

def PeakAt (p m : ℕ) (u : PowerSeries ℤ) : Prop :=
  (¬ (p : ℤ) ∣ PowerSeries.coeff m u) ∧
  ∀ i > m, (p : ℤ) ∣ PowerSeries.coeff i u

def PeakTop {r : ℕ} (p : ℕ) (Y : Fin r → PowerSeries ℤ)
    (u : PowerSeries ℤ) : Prop :=
  ∃ (c : ℤ) (q : Polynomial ℤ), c ≠ 0 ∧ (¬ (p : ℤ) ∣ q.leadingCoeff) ∧
    ∃ P : Fin r → Polynomial ℤ, (∀ i, (P i).natDegree ≤ q.natDegree) ∧
      (c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
        ∑ i, (P i : PowerSeries ℤ) * Y i

def PeakBase {r : ℕ} (p : ℕ) (B : Fin r → PowerSeries ℤ)
    (u : PowerSeries ℤ) : Prop :=
  ∃ b : Polynomial ℤ, (∃ h, ¬ (p : ℤ) ∣ b.coeff h) ∧
    ∃ a : Fin r → Polynomial ℤ, (b : PowerSeries ℤ) * u =
       ∑ i, (a i : PowerSeries ℤ) * B i

def peakDiag (F : Polynomial ℚ) (u : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (F.eval (n : ℚ)).num * PowerSeries.coeff n u

@[simp] theorem coeff_peakDiag (F : Polynomial ℚ) (u : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (peakDiag F u) =
      (F.eval (n : ℚ)).num * PowerSeries.coeff n u := by
  simp [peakDiag]

def PeakIntegral (F : Polynomial ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, F.eval (n : ℚ) = (z : ℚ)

end Ruzsa

