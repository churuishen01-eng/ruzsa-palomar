module

public import Ruzsa.Bounds

@[expose] public section

/-! Initial rows and fixed-denominator representatives for the value at infinity. -/

noncomputable section
namespace Ruzsa.EulerData
open Polynomial Finset

variable {r : ℕ} (S : EulerData r)

theorem top_first_of_ne_one (p : ℕ) (hp : p ≠ 1) :
    S.Top p S.g (Pi.single S.z 1) := by
  have h1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro h
    have hd : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h)
    exact hp (Nat.eq_one_of_dvd_one hd)
  refine ⟨1,1,one_ne_zero,by simpa using h1,
    fun i => if i = S.z then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = S.z <;> simp [hi]
  · rw [sum_eq_single S.z]
    · simp [g]
    · intro i _ hi
      simp [hi]
    · simp
  · intro i
    by_cases hi : i = S.z
    · subst i
      simp
    · simp [hi]

theorem top_first (p : ℕ) [hp : Fact p.Prime] :
    S.Top p S.g (Pi.single S.z 1) :=
  S.top_first_of_ne_one p hp.out.ne_one

theorem top_of_rows {p L d : ℕ} [hp : Fact p.Prime]
    (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff) (hd : 0 < d)
    {W : ℕ → Fin r → ℤ[X]} (hw : S.Rows L d W)
    (hdeg : ∀ j ≤ L, ∀ i, (W j i).natDegree ≤ L * S.Q.natDegree)
    (j : ℕ) (hj : j ≤ L) :
    S.Top p (bop j S.g)
      (fun i => ((W j i).coeff (L*S.Q.natDegree) : ℚ) /
        ((d : ℚ) * (S.Q.leadingCoeff : ℚ)^L)) := by
  refine ⟨(d : ℤ),S.Q^L,by exact_mod_cast hd.ne',?_,W j,?_,?_,?_⟩
  · rw [leadingCoeff_pow]
    exact fun h => hq ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow h)
  · intro i
    rw [natDegree_pow]
    exact hdeg j hj i
  · have he := hw j hj
    rw [Polynomial.coe_mul, Polynomial.coe_C] at he
    simpa using he
  · intro i
    have hQ' : (S.Q.leadingCoeff : ℚ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr S.hQ
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [natDegree_pow, leadingCoeff_pow, Int.cast_pow, Int.cast_natCast]
    exact (mul_div_cancel₀ _ (mul_ne_zero hd' (pow_ne_zero L hQ'))).symm

end Ruzsa.EulerData

