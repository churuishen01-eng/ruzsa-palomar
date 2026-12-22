module

public import Ruzsa.Bounds
public import Ruzsa.Raw
public import Ruzsa.Regular

@[expose] public section

/-! A single selected jet suffices for the degree bound at infinity. -/

namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

theorem regular_of_sumBound (h : S.SumBound) : S.Regular := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (B : ℝ))
  apply regular_natDegree S.hr S.Q S.hQ S.C S.upper S.P S.P_zero S.P_succ N
  intro j
  let i : Fin (j+1+1) := ⟨j, by omega⟩
  let b (k : Fin (j+1+1)) : Bool := decide (k=i)
  obtain ⟨V,P,hV,hsize,he⟩ := hB (j+1) (by omega) b
  have hone : (∑ k, if b k then bop k.val S.g else 0) = bop j S.g := by
    simp [b,i]
  rw [hone] at he
  refine ⟨V,P,hV,?_,S.raw_single j V P he⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  apply hsize.trans
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hN.le _

end Ruzsa.EulerData

