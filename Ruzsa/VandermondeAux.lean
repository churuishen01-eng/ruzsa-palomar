module

public import Mathlib

@[expose] public section

/-!
Auxiliary bounds for the polynomial Vandermonde argument. All integrality
claims are made inside the commutative polynomial ring before evaluation.
-/

noncomputable section

open Polynomial Finset

namespace Ruzsa.Vander

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℚ

variable {r n : ℕ}

def intAt (A : Mat r) : Subring ℚ[X] :=
  Subring.comap (aeval A).toRingHom
    ((Int.castRingHom ℚ).mapMatrix (m := Fin r)).range

lemma mem_intAt_iff (A : Mat r) (P : ℚ[X]) :
    P ∈ intAt A ↔ ∀ i j, ∃ z : ℤ, aeval A P i j = (z : ℚ) := by
  rw [intAt, Subring.mem_comap, RingHom.mem_range]
  constructor
  · rintro ⟨M, h⟩ i j
    exact ⟨M i j, congrArg (fun U : Mat r => U i j) h.symm⟩
  · intro h
    choose f hf using h
    refine ⟨Matrix.of f, ?_⟩
    ext i j
    exact (hf i j).symm

lemma nat_mul_apply (A : Mat r) (d : ℕ) (P : ℚ[X]) (i j : Fin r) :
    aeval A ((d : ℚ[X]) * P) i j = (d : ℚ) * aeval A P i j := by
  rw [map_mul, map_natCast, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]

lemma det_mem_intAt (A : Mat r) (M : Matrix (Fin n) (Fin n) ℚ[X])
    (h : ∀ i j, M i j ∈ intAt A) : M.det ∈ intAt A := by
  rw [Matrix.det_apply']
  apply (intAt A).sum_mem
  intro σ _
  exact (intAt A).mul_mem (intCast_mem _ _) ((intAt A).prod_mem fun i _ => h _ _)

/-- Entrywise bounds, with no choice of a matrix norm. -/
def entryBound (A : Mat r) (P : ℚ[X]) (b : ℝ) : Prop :=
  ∀ i j, |(aeval A P i j : ℝ)| ≤ b

lemma bound_mul (A : Mat r) (P Q : ℚ[X]) {b c : ℝ} (hb : entryBound A P b)
    (hc : entryBound A Q c) : entryBound A (P*Q) ((r : ℝ)*b*c) := by
  intro i j
  rw [map_mul, Matrix.mul_apply, Rat.cast_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _k : Fin r, b*c := by
      apply sum_le_sum
      intro k _
      rw [Rat.cast_mul, abs_mul]
      exact mul_le_mul (hb i k) (hc k j) (abs_nonneg _) ((abs_nonneg _).trans (hb i k))
    _ = _ := by simp [mul_assoc]

lemma bound_one (A : Mat r) : entryBound A 1 1 := by
  intro i j
  rw [map_one, Matrix.one_apply]
  split <;> simp

lemma eq_zero_of_small (A : Mat r) (P : ℚ[X]) (hP : P ∈ intAt A)
    (hs : ∀ i j, |(aeval A P i j : ℝ)| < 1) : aeval A P = 0 := by
  ext i j
  obtain ⟨z, hz⟩ := (mem_intAt_iff A P).mp hP i j
  rw [Matrix.zero_apply, hz]
  by_contra h
  have hn : z ≠ 0 := by exact_mod_cast h
  have hlo : (1 : ℝ) ≤ |((z : ℚ) : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact not_lt_of_ge hlo (by simpa only [hz] using hs i j)

/-- A polynomial dividing a finite product of rational linear terms. -/
def covered (P : ℚ[X]) : Prop :=
  ∃ s : ℕ, ∃ α : Fin s → ℚ, P ∣ ∏ i, (X - C (α i))

lemma covered_one : covered 1 := ⟨0, fun _ => 0, one_dvd _⟩

lemma covered_mul {P Q : ℚ[X]} (hp : covered P) (hq : covered Q) : covered (P*Q) := by
  obtain ⟨a, u, hu⟩ := hp
  obtain ⟨b, v, hv⟩ := hq
  refine ⟨a+b, Fin.append u v, ?_⟩
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact mul_dvd_mul hu hv

lemma covered_prod {ι : Type*} (S : Finset ι) (P : ι → ℚ[X])
    (hp : ∀ i ∈ S, covered (P i)) : covered (∏ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using covered_one
  | @insert a S ha ih =>
    rw [prod_insert ha]
    exact covered_mul (hp a (mem_insert_self _ _)) (ih fun i hi => hp i (mem_insert_of_mem hi))

lemma covered_const {a : ℚ} (ha : a ≠ 0) : covered (C a) := by
  refine ⟨0, fun _ => 0, C (a⁻¹), ?_⟩
  simp [← map_mul, ha]

lemma covered_affine (a b : ℚ) (hne : b = 0 → a ≠ 0) :
    covered (C a + C b * X) := by
  by_cases h : b = 0
  · simpa [h] using covered_const (hne h)
  refine ⟨1, fun _ => -a/b, C (b⁻¹), ?_⟩
  simp only [Fin.prod_univ_one]
  have hmul : C b * C (b⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]
  calc
    _ = X + C a * C (b⁻¹) := by simp [div_eq_mul_inv, map_mul]
    _ = (C a + C b * X) * C (b⁻¹) := by
      linear_combination -X * hmul

lemma covered_annihilator (A : Mat r) {P : ℚ[X]} (hp : covered P)
    (h : aeval A P = 0) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ, aeval A (∏ i, (X - C (α i))) = 0 := by
  obtain ⟨s, α, g, hg⟩ := hp
  exact ⟨s, α, by rw [hg, map_mul, h, zero_mul]⟩

/-- An affine grid with positive spacing in the rational direction. -/
def grid (h : ℕ) (i : Fin n) : ℚ[X] :=
  C ((i.val % h : ℕ) : ℚ) + C ((i.val / h : ℕ) : ℚ) * X

lemma covered_diff (h : ℕ) (i j : Fin n) (hij : i < j) :
    covered (grid h j - grid h i) := by
  simp only [grid]
  rw [show ∀ a b c d : ℚ[X], a+b*X-(c+d*X) = (a-c)+(b-d)*X from
    fun _ _ _ _ => by ring, ← map_sub, ← map_sub]
  apply covered_affine
  intro heq
  rw [sub_eq_zero, Nat.cast_inj] at heq
  intro heq'
  rw [sub_eq_zero, Nat.cast_inj] at heq'
  have h1 := Nat.mod_add_div j.val h
  rw [heq, heq', Nat.mod_add_div] at h1
  exact (ne_of_lt hij) (Fin.ext h1)

lemma grid_apply (A : Mat r) (h : ℕ) (i : Fin n) (a b : Fin r) :
    aeval A (grid h i) a b =
       (if a = b then ((i.val % h : ℕ) : ℚ) else 0) +
       (i.val / h : ℕ) * A a b := by
  rw [grid, C_eq_natCast, C_eq_natCast, map_add, Matrix.add_apply,
    nat_mul_apply, aeval_X, aeval_natCast, Matrix.natCast_apply]
  split <;> simp

lemma bound_grid (A : Mat r) {B : ℝ} (hB : ∀ i j, |(A i j : ℝ)| ≤ B)
    {h R : ℕ} (hh : 0 < h) (hR : (R : ℝ)*B ≤ h) (i : Fin (R*h)) :
    entryBound A (grid h i) (2*h) := by
  intro a b
  rw [grid_apply, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  refine (abs_add_le ..).trans ?_
  have hl : |((if a = b then ((i.val % h : ℕ) : ℚ) else 0 : ℚ) : ℝ)| ≤ h := by
    split
    · rw [Rat.cast_natCast, abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.mod_lt i.val hh).le
    · simp
  have hd : ((i.val / h : ℕ) : ℝ) ≤ R := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hh).mpr i.isLt).le
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (i.val / h : ℕ))]
  have hu := (mul_le_mul hd (hB a b) (abs_nonneg _) (Nat.cast_nonneg R)).trans hR
  linarith

lemma bound_prod (A : Mat r) {ι : Type*} (s : Finset ι) (P : ι → ℚ[X])
    {c : ℝ} (hp : ∀ i ∈ s, entryBound A (P i) c) :
    entryBound A (∏ i ∈ s, P i) (((r:ℝ)*c)^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_one A
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact bound_mul _ _ _ (hp a (mem_insert_self _ _))
      (ih fun i hi => hp i (mem_insert_of_mem hi))

def pairs (n : ℕ) : Finset (Σ _ : Fin n, Fin n) :=
  (univ : Finset (Fin n)).sigma fun i => Ioi i

lemma twice_card_pairs (n : ℕ) : (pairs n).card * 2 = n * (n-1) := by
  rw [pairs, card_sigma]
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n-1-i), sum_range_reflect (fun i => i),
    sum_range_id_mul_two]

lemma vandermonde_pairs (v : Fin n → ℚ[X]) :
    (Matrix.vandermonde v).det = ∏ a ∈ pairs n, (v a.2 - v a.1) := by
  rw [Matrix.det_vandermonde, pairs, prod_sigma]

lemma covered_vandermonde (h n : ℕ) :
    covered (Matrix.vandermonde (grid h : Fin n → ℚ[X])).det := by
  rw [vandermonde_pairs]
  apply covered_prod
  intro a ha
  exact covered_diff h _ _ (mem_Ioi.mp (mem_sigma.mp ha).2)

lemma bound_vandermonde (A : Mat r) {B : ℝ} (hB : ∀ i j, |(A i j : ℝ)| ≤ B)
    {h R : ℕ} (hh : 0 < h) (hR : (R : ℝ)*B ≤ h) :
    entryBound A (Matrix.vandermonde (grid h : Fin (R*h) → ℚ[X])).det
      (((r:ℝ)*(4*h))^(pairs (R*h)).card) := by
  rw [vandermonde_pairs]
  apply bound_prod
  intro a _ i j
  rw [map_sub, Matrix.sub_apply, Rat.cast_sub]
  refine (abs_sub ..).trans ?_
  linarith [bound_grid A hB hh hR a.1 i j, bound_grid A hB hh hR a.2 i j]

end Ruzsa.Vander

