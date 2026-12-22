module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

namespace Ruzsa

open Polynomial

/-- A content argument clears each coefficient, including the zero polynomial case. -/
theorem coeff_dvd_of_cleared {H P R : ℤ[X]} {D : ℤ}
    (h : H * P = C D * R) (i j : ℕ) :
    D ∣ H.coeff i * P.coeff j := by
  have hd : D ∣ (H * P).content := dvd_content_iff_C_dvd.mpr ⟨R, h⟩
  rw [content_mul] at hd
  exact hd.trans (mul_dvd_mul (content_dvd_coeff i) (content_dvd_coeff j))

theorem leadingCoeff_dvd_of_cleared {H P R : ℤ[X]} {D : ℤ}
    (h : H * P = C D * R) (j : ℕ) :
    D ∣ H.leadingCoeff * P.coeff j :=
  coeff_dvd_of_cleared h H.natDegree j

end Ruzsa

