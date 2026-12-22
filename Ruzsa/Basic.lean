module

public import Mathlib

@[expose] public section

/-! Coefficientwise operations used for the Newton transform. -/
noncomputable section
namespace Ruzsa

def bop (j : ℕ) (g : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (n.choose j : ℤ) * PowerSeries.coeff n g

@[simp] theorem coeff_bop (j : ℕ) (g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (bop j g) = (n.choose j : ℤ) * PowerSeries.coeff n g := by
  simp [bop]

@[simp] theorem bop_zero (g : PowerSeries ℤ) : bop 0 g = g := by
  ext n
  simp

def theta (g : PowerSeries ℤ) : PowerSeries ℤ := bop 1 g

@[simp] theorem coeff_theta (g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (theta g) = (n : ℤ) * PowerSeries.coeff n g := by
  simp [theta]

end Ruzsa

