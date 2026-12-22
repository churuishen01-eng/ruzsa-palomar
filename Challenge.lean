module

public import Mathlib

/-!
# Congruence-preserving integer sequences

The first two statements are Conjectures 2 and 1, respectively, in
Delaygue and Rivoal, arXiv:2102.01534v2, pp. 3–4. Here the upper limit
is in the extended nonnegative reals. The exponent uses real division.
The index 0 does not affect the upper limit and is included in the
polynomial identity. The third statement tests sharpness at exp(1).

Each proof hole belongs only to this specification. The implementation
exports the same names independently. Never import the two files together.
-/

public section

open Polynomial Filter
open scoped ENNReal

namespace Ruzsa

/-- Prime steps suffice for one rational polynomial on all natural indices. -/
theorem primary_pseudo_polynomial (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  sorry

/-- The all-moduli formulation. The zero step contributes only zero dividing zero. -/
theorem ruzsa_conjecture (a : ℕ → ℤ)
    (ha : ∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n)
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  sorry

/-- A nonpolynomial example at equality, even with every modulus. -/
theorem ruzsa_sharpness :
    ∃ a : ℕ → ℤ,
      (∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n) ∧
      Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop =
        ENNReal.ofReal (Real.exp 1) ∧
      ¬ ∃ P : ℚ[X], ∀ n : ℕ, (a n : ℚ) = P.eval (n:ℚ) := by
  sorry

end Ruzsa
