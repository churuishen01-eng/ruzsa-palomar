module

public import Ruzsa.Basic

@[expose] public section

/-! Bounds needed on the columns of a formal series. -/

noncomputable section
namespace Ruzsa
open Polynomial

def ShortJet (g : PowerSeries ℤ) (R : ℕ) (u : PowerSeries ℤ) : Prop :=
  ∃ d : ℕ, d ≤ R ∧ ∃ c : Fin (d+1) → ℤ,
    (∀ j, (c j).natAbs ≤ R) ∧ u = ∑ j, (c j : PowerSeries ℤ) * bop j.val g

def Controlled (g : PowerSeries ℤ) : Prop :=
  (∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {R : ℕ}, 1 ≤ R →
    ∀ f : ι → PowerSeries ℤ, (∀ i, ShortJet g R (f i)) →
    ∀ l : ι → ℕ, (∀ i, l i ≤ R) →
    ∀ c : ι → ℤ,
      (∀ n < K * R, ∑ i, c i * PowerSeries.coeff n (PowerSeries.X ^ l i * f i) = 0) →
      ∑ i, (c i : PowerSeries ℤ) * (PowerSeries.X ^ l i * f i) = 0) ∧
  (∀ K : ℕ, ∃ B : ℕ, ∀ {R : ℕ}, 1 ≤ R →
    ∀ u, ShortJet g R u → ∀ l : ℕ, l ≤ R → ∀ n < K * R,
      |((PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ l * u) : ℤ) : ℝ)| ≤ Real.exp ((B : ℝ) * R))

def RowIndep {ι : Type} [Fintype ι] (Y : ι → PowerSeries ℤ) : Prop :=
  ∀ P : ι → ℤ[X], (∑ i, (P i : PowerSeries ℤ) * Y i) = 0 → ∀ i, P i = 0

end Ruzsa

