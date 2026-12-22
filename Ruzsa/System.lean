module

public import Ruzsa.Control
public import Ruzsa.Theta
public import Ruzsa.PeakDefs

@[expose] public section

/-! Common integral companion systems and their leading matrices at infinity. -/
noncomputable section
namespace Ruzsa
open Polynomial

structure EulerData (r : ℕ) where
  hr : 0 < r
  Y : Fin r → PowerSeries ℤ
  Q : ℤ[X]
  C : Matrix (Fin r) (Fin r) ℤ[X]
  hQ : Q ≠ 0
  indep : RowIndep Y
  upper : ∀ i j : Fin r, i.val + 1 < r →
    C i j = if i.val + 1 = j.val then Q else 0
  sys : ∀ i, (Q : PowerSeries ℤ) * theta (Y i) = ∑ j, (C i j : PowerSeries ℤ) * Y j
  cyclic : ∀ i : Fin r, Y i = theta^[i.val] (Y ⟨0,hr⟩)

namespace EulerData
variable {r : ℕ} (S : EulerData r)
def z : Fin r := ⟨0,S.hr⟩
def g : PowerSeries ℤ := S.Y S.z
def Regular : Prop := ∀ i j, (S.C i j).natDegree ≤ S.Q.natDegree
def A : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => ((S.C i j).coeff S.Q.natDegree : ℚ) / (S.Q.leadingCoeff : ℚ)

def P : ℕ → Fin r → ℤ[X]
  | 0 => fun i => if i.val = 0 then 1 else 0
  | n+1 => fun i => S.Q * (X * derivative (P n i)) -
      (n : ℤ[X]) * (S.Q + X * derivative S.Q) * P n i + ∑ j, P n j * S.C j i

theorem P_zero (i : Fin r) : S.P 0 i = if i.val = 0 then 1 else 0 := rfl
theorem P_succ (n : ℕ) (i : Fin r) :
    S.P (n+1) i = S.Q * (X * derivative (S.P n i)) -
      (n : ℤ[X]) * (S.Q + X * derivative S.Q) * S.P n i +
      ∑ j, S.P n j * S.C j i := rfl

def raw (L j : ℕ) (i : Fin r) : ℤ[X] :=
  Polynomial.C ((L.factorial / j.factorial : ℕ) : ℤ) * S.Q ^ (L-j) * S.P j i

def Rows (L d : ℕ) (W : ℕ → Fin r → ℤ[X]) : Prop :=
  ∀ j ≤ L, ((Polynomial.C (d : ℤ) * S.Q^L : ℤ[X]) : PowerSeries ℤ) * bop j S.g =
    ∑ i, (W j i : PowerSeries ℤ) * S.Y i

/-- An integral power series against an independent family, with a prescribed
value in the fibre at infinity. The scalar c need not be a p-unit. -/
def Top (p : ℕ) (u : PowerSeries ℤ) (v : Fin r → ℚ) : Prop :=
  ∃ (c : ℤ) (q : ℤ[X]), c ≠ 0 ∧ (¬ (p : ℤ) ∣ q.leadingCoeff) ∧
    ∃ P : Fin r → ℤ[X], (∀ i, (P i).natDegree ≤ q.natDegree) ∧
       ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
          ∑ i, (P i : PowerSeries ℤ) * S.Y i) ∧
        ∀ i, ((P i).coeff q.natDegree : ℚ) = c * (q.leadingCoeff : ℚ) * v i

end EulerData
end Ruzsa

