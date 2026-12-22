module

public import Ruzsa.Basic

@[expose] public section

/-! Euler differentiation and its integral divided powers on formal series. -/

noncomputable section
namespace Ruzsa

theorem theta_eq_X_derivative (g : PowerSeries ℤ) :
    theta g = PowerSeries.X * PowerSeries.derivative g := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_theta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      Nat.cast_succ, mul_comm]

@[simp] theorem theta_zero : theta 0 = 0 := by
  simp [theta_eq_X_derivative]

@[simp] theorem theta_one : theta 1 = 0 := by
  rw [theta_eq_X_derivative, PowerSeries.derivative_one, mul_zero]

@[simp] theorem theta_natCast (n : ℕ) : theta (n : PowerSeries ℤ) = 0 := by
  rw [theta_eq_X_derivative, Derivation.map_natCast, mul_zero]

@[simp] theorem theta_intCast (c : ℤ) : theta (c : PowerSeries ℤ) = 0 := by
  rw [theta_eq_X_derivative, Derivation.map_intCast, mul_zero]

@[simp] theorem theta_add (f g : PowerSeries ℤ) :
    theta (f + g) = theta f + theta g := by
  simp only [theta_eq_X_derivative, map_add, mul_add]

@[simp] theorem theta_sub (f g : PowerSeries ℤ) :
    theta (f - g) = theta f - theta g := by
  simp only [theta_eq_X_derivative, map_sub, mul_sub]

theorem theta_mul (f g : PowerSeries ℤ) :
    theta (f * g) = theta f * g + f * theta g := by
  simp only [theta_eq_X_derivative, Derivation.leibniz, smul_eq_mul]
  ring

@[simp] theorem theta_polynomial (q : Polynomial ℤ) :
    theta (q : PowerSeries ℤ) =
      ((Polynomial.X * Polynomial.derivative q : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [theta_eq_X_derivative, PowerSeries.derivative_coe, Polynomial.coe_mul, Polynomial.coe_X]

theorem theta_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) := by
  simp only [theta_eq_X_derivative, map_sum, Finset.mul_sum]

theorem theta_pow (g : PowerSeries ℤ) (n : ℕ) :
    theta (g ^ n) = (n : PowerSeries ℤ) * g ^ (n - 1) * theta g := by
  simp only [theta_eq_X_derivative, PowerSeries.derivative_pow]
  ring

theorem bop_succ (n : ℕ) (g : PowerSeries ℤ) :
    ((n + 1 : ℕ) : PowerSeries ℤ) * bop (n + 1) g =
      theta (bop n g) - (n : PowerSeries ℤ) * bop n g := by
  ext k
  simp only [PowerSeries.coeff_natCast_mul, coeff_bop, map_sub, coeff_theta]
  by_cases h : n ≤ k
  · have hk := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq k n)
    simp only [Nat.cast_mul, Nat.cast_sub h] at hk
    rw [← mul_assoc, mul_comm _ (k.choose (n + 1) : ℤ), hk]
    ring
  · have hlt : k < n := not_le.mp h
    simp [Nat.choose_eq_zero_of_lt hlt,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]


theorem theta_pow_mul (q : PowerSeries ℤ) (n : ℕ) :
    theta (q ^ n) * q = (n : PowerSeries ℤ) * q ^ n * theta q := by
  cases n with
  | zero => simp
  | succ n =>
    rw [theta_pow, Nat.succ_sub_one, pow_succ]
    ring

/-- The scaled recurrence has no division, also when q is zero. -/
theorem bop_scaled_succ (q g : PowerSeries ℤ) (n : ℕ) :
    ((n + 1).factorial : PowerSeries ℤ) * q ^ (n + 1) * bop (n + 1) g =
      q * theta ((n.factorial : PowerSeries ℤ) * q ^ n * bop n g) -
        (n : PowerSeries ℤ) * (q + theta q) *
          ((n.factorial : PowerSeries ℤ) * q ^ n * bop n g) := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  rw [show (((n + 1 : ℕ) : PowerSeries ℤ) * n.factorial) * (q ^ n * q) * bop (n+1) g =
      n.factorial * q ^ n * q * (((n + 1 : ℕ) : PowerSeries ℤ) * bop (n+1) g) by ring,
    bop_succ]
  simp only [theta_mul, theta_natCast, zero_mul, zero_add]
  linear_combination -(n.factorial : PowerSeries ℤ) * bop n g * theta_pow_mul q n

/-- Differentiate a finite linear combination using the given first-order system. -/
theorem theta_system_sum {ι : Type*} [Fintype ι] (q : PowerSeries ℤ)
    (Y A : ι → PowerSeries ℤ) (C : ι → ι → PowerSeries ℤ)
    (hsys : ∀ i, q * theta (Y i) = ∑ j, C i j * Y j) (n : ℕ) :
    q * theta (∑ i, A i * Y i) -
        (n : PowerSeries ℤ) * (q + theta q) * (∑ i, A i * Y i) =
      ∑ i, (q * theta (A i) - n * (q + theta q) * A i +
        ∑ j, A j * C j i) * Y i := by
  have hf : (∑ i, (∑ j, A j * C j i) * Y i) = ∑ j, A j * (q * theta (Y j)) := by
    simp_rw [Finset.sum_mul, hsys, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [theta_sum]
  simp only [add_mul, Finset.sum_add_distrib, hf]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [theta_mul]
  ring

open Polynomial in
theorem bop_system_identity {r : ℕ} (hr : 0 < r) (Y : Fin r → PowerSeries ℤ)
    (Q : ℤ[X]) (C : Matrix (Fin r) (Fin r) ℤ[X])
    (hsys : ∀ i, (Q : PowerSeries ℤ) * theta (Y i) =
      ∑ j, (C i j : PowerSeries ℤ) * Y j)
    (P : ℕ → Fin r → ℤ[X])
    (h0 : ∀ i, P 0 i = if i.val = 0 then 1 else 0)
    (hstep : ∀ n i, P (n+1) i = Q * (X * derivative (P n i)) -
      (n : ℤ[X]) * (Q + X * derivative Q) * P n i + ∑ j, P n j * C j i)
    (n : ℕ) :
    (n.factorial : PowerSeries ℤ) * (Q : PowerSeries ℤ) ^ n * bop n (Y ⟨0,hr⟩) =
      ∑ i, (P n i : PowerSeries ℤ) * Y i := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single (⟨0,hr⟩ : Fin r)]
    · simp [h0]
    · intro i _ hi
      have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [h0, h]
    · simp
  | succ n ih =>
    rw [bop_scaled_succ, ih, theta_system_sum _ Y _ (fun i j => (C i j : PowerSeries ℤ)) hsys]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun u : PowerSeries ℤ => u * Y i)
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (hstep n i).symm
    simp only [map_add, map_sub, map_mul, map_natCast, map_sum] at h
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply, theta_polynomial, Polynomial.coe_mul,
      Polynomial.coe_X] using h

end Ruzsa

