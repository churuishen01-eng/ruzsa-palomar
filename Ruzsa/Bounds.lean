module

public import Ruzsa.System

@[expose] public section
noncomputable section
namespace Ruzsa.EulerData
open Polynomial
variable {r : ℕ} (S : EulerData r)

/-- Common denominator estimate with the regular bound on degrees. -/
def RowBound : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L →
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((C : ℝ) * L) ∧
      ∃ W : ℕ → Fin r → ℤ[X], S.Rows L d W ∧
        ∀ j ≤ L, ∀ i, (W j i).natDegree ≤ L * S.Q.natDegree

/-- A nonzero small polynomial denominator for every 0/1 sum of jets. -/
def SumBound : Prop :=
  ∃ B : ℕ, ∀ L : ℕ, 1 ≤ L →
    ∀ b : Fin (L+1) → Bool, ∃ (V : ℤ[X]) (P : Fin r → ℤ[X]),
      V ≠ 0 ∧ (V.leadingCoeff.natAbs : ℝ) ≤ Real.exp ((B : ℝ) * L) ∧
      (V : PowerSeries ℤ) * (∑ j, if b j then bop j.val S.g else 0) =
        ∑ i, (P i : PowerSeries ℤ) * S.Y i

end Ruzsa.EulerData

