module

public import Mathlib

@[expose] public section

/-!
# Small integral relations for the Ruzsa argument

The size of the selected system is measured by the rank of the rows over ℚ.
Consequently the number of original equations does not enter the height bound.
-/

namespace Ruzsa

open Matrix

section SmallKernel

attribute [local instance] Matrix.seminormedAddCommGroup

private theorem siegel_rpow_bound (m n K C : ℕ)
    (hm : m + K ≤ n) (hn : n ≤ C * K) (hK : 0 < K)
    (B : ℝ) (hB : 0 ≤ B) (hB' : B ≤ Real.exp ((C : ℝ) * K)) :
    ((n : ℝ) * B) ^ ((m : ℝ) / ((n : ℝ) - m)) ≤
      Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hm' : (m : ℝ) + K ≤ n := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ (C : ℝ) * K := by exact_mod_cast hn
  have hs : (K : ℝ) ≤ (n : ℝ) - m := by linarith
  have hd := hk.trans_le hs
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ C := by
    rw [div_le_iff₀ hd]
    exact (show (m : ℝ) ≤ C * (K : ℝ) by linarith).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
  have ha : (n : ℝ) ≤ Real.exp ((C : ℝ) * K) := by
    linarith [Real.add_one_le_exp ((C : ℝ) * K)]
  have hb : (n : ℝ) * B ≤ Real.exp ((C : ℝ) * K + (C : ℝ) * K) := by
    rw [Real.exp_add]
    exact mul_le_mul ha hB' hB (Real.exp_pos _).le
  refine (Real.rpow_le_rpow (by positivity) hb
    (div_nonneg (Nat.cast_nonneg m) hd.le)).trans ?_
  rw [← Real.exp_mul, Real.exp_le_exp]
  calc
    _ ≤ ((C : ℝ) * K + (C : ℝ) * K) * C :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by push_cast; ring

private theorem siegel_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (K C : ℕ) (hK : 0 < K)
    (hn : Fintype.card κ ≤ C * K)
    (hm : Fintype.card ι + K ≤ Fintype.card κ)
    (hsize : ∀ i j, |(A i j : ℝ)| ≤ Real.exp ((C : ℝ) * K)) :
    ∃ t : κ → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j, |(t j : ℝ)| ≤ Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  classical
  have hlt : Fintype.card ι < Fintype.card κ := by omega
  by_cases hp : 0 < Fintype.card ι
  · obtain ⟨t, ht, heq, hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hp
    have ha : max 1 ‖A‖ ≤ Real.exp ((C : ℝ) * K) := by
      refine max_le (Real.one_le_exp (by positivity)) ?_
      rw [Matrix.norm_le_iff (Real.exp_pos _).le]
      intro i j
      rw [Int.norm_eq_abs]
      exact hsize i j
    refine ⟨t, ht, heq, fun j ↦ ?_⟩
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm t j).trans
      (hb.trans (siegel_rpow_bound _ _ _ _ hm hn hK _ (by positivity) ha))
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
    · intro hz
      obtain ⟨j⟩ := ‹Nonempty κ›
      exact one_ne_zero (congrFun hz j)
    · exact funext fun i ↦ isEmptyElim i
    · intro j
      simpa using (Real.one_le_exp (show (0 : ℝ) ≤ ((2 * C * C : ℕ) : ℝ) * K by positivity))

/-- A system of integer equations with at least K dimensions of freedom
has a small nonzero integral solution. Only the number of columns is bounded. -/
theorem exists_small_int_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (K C : ℕ) (hK : 0 < K)
    (hn : Fintype.card κ ≤ C * K)
    (hrank : (A.map (fun z : ℤ => (z : ℚ))).rank + K ≤ Fintype.card κ)
    (hsize : ∀ i j, |(A i j : ℝ)| ≤ Real.exp ((C : ℝ) * K)) :
    ∃ t : κ → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j, |(t j : ℝ)| ≤ Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  classical
  let v : ι → κ → ℚ := fun i j ↦ A i j
  obtain ⟨J, f, hf, hspan, hli⟩ := exists_linearIndependent' ℚ v
  let : Finite J := Finite.of_injective f hf
  let : Fintype J := Fintype.ofFinite J
  have hcard : Fintype.card J + K ≤ Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hspan]
    rw [← Matrix.finrank_span_range_row] at hrank
    exact hrank
  let B : Matrix J κ ℤ := Matrix.of fun i j ↦ A (f i) j
  obtain ⟨t, ht, heq, hb⟩ :=
    siegel_rows B K C hK hn hcard (fun i j ↦ hsize (f i) j)
  refine ⟨t, ht, ?_, hb⟩
  have hzero : ∀ x ∈ Submodule.span ℚ (Set.range (v ∘ f)),
      ∑ k, x k * (t k : ℚ) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      have hi := congrFun heq i
      rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at hi
      change ∑ k, (B i k : ℚ) * (t k : ℚ) = 0
      exact_mod_cast hi
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  rw [hspan] at hzero
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply]
  have h := hzero (v i) (Submodule.subset_span (Set.mem_range_self i))
  change ∑ k, (A i k : ℚ) * (t k : ℚ) = 0 at h
  exact_mod_cast h

/-- Kernel-dimension formulation with a prescribed independent family of witnesses. -/
theorem exists_small_int_kernel_of_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (K C : ℕ) (hK : 0 < K)
    (hn : Fintype.card κ ≤ C * K)
    (v : Fin K → κ → ℚ) (hli : LinearIndependent ℚ v)
    (hker : ∀ i, (A.map (fun z : ℤ => (z : ℚ))).mulVec (v i) = 0)
    (hsize : ∀ i j, |(A i j : ℝ)| ≤ Real.exp ((C : ℝ) * K)) :
    ∃ t : κ → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j, |(t j : ℝ)| ≤ Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  classical
  refine exists_small_int_kernel A K C hK hn ?_ hsize
  let V : Matrix (Fin K) κ ℚ := Matrix.of v
  have hv : V.rank = K := by
    have hr : LinearIndependent ℚ V.row := hli
    simpa using hr.rank_matrix
  have hz : A.map (fun z : ℤ => (z : ℚ)) * Vᵀ = 0 := by
    ext i j
    exact congrFun (hker j) i
  simpa only [Matrix.rank_transpose, hv] using Matrix.rank_add_rank_le_card_of_mul_eq_zero hz

end SmallKernel


section CommonClearer

private theorem siegel_lcm_pow_dvd {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ i, 0 < d i) (K U : ℕ) (hu : 0 < U)
    (h : ∀ i, d i ^ K ∣ U) : (s.lcm d) ^ K ∣ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha : d i ≠ 0 := (hd i).ne'
    have hb : s.lcm d ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ ↦ (hd j).ne')
    have hab : (d i).lcm (s.lcm d) ≠ 0 := lcm_ne_zero_iff.mpr ⟨ha, hb⟩
    have h₁ := (Nat.factorization_le_iff_dvd (pow_ne_zero K ha) hu.ne').mpr (h i)
    have h₂ := (Nat.factorization_le_iff_dvd (pow_ne_zero K hb) hu.ne').mpr ih
    rw [Finset.lcm_insert]
    change (d i).lcm (s.lcm d) ^ K ∣ U
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero K hab) hu.ne']
    intro p
    have hp := h₁ p
    have hp' := h₂ p
    simp only [Nat.factorization_pow, Nat.factorization_lcm ha hb,
      smul_apply, Finsupp.sup_apply] at hp hp' ⊢
    rcases le_total ((d i).factorization p) ((s.lcm d).factorization p) with h | h
    · rw [max_eq_right h]
      exact hp'
    · rw [max_eq_left h]
      exact hp

private def siegel_flip {ι : Type*} [DecidableEq ι] (i : ι) : Equiv.Perm (ι → Bool) where
  toFun b j := if j = i then !(b j) else b j
  invFun b j := if j = i then !(b j) else b j
  left_inv b := by funext j; by_cases h : j = i <;> simp [h]
  right_inv b := by funext j; by_cases h : j = i <;> simp [h]

private theorem siegel_min_clearer {β : Type*} (W : β → ℤ) (D : ℕ) (hD : 0 < D) :
    ∃ d : ℕ, 0 < d ∧ (∀ k, (D : ℤ) ∣ (d : ℤ) * W k) ∧
      ∀ u : ℕ, (∀ k, (D : ℤ) ∣ (u : ℤ) * W k) → d ∣ u := by
  classical
  let P : ℕ → Prop := fun d ↦ 0 < d ∧ ∀ k, (D : ℤ) ∣ (d : ℤ) * W k
  have he : ∃ d, P d := ⟨D, hD, fun _ ↦ dvd_mul_right _ _⟩
  let d := Nat.find he
  have hd : P d := Nat.find_spec he
  refine ⟨d, hd.1, hd.2, ?_⟩
  intro u hu
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hn
  refine (Nat.find_min he (Nat.mod_lt u hd.1)) ⟨Nat.pos_of_ne_zero hn, ?_⟩
  intro k
  have hc : (u : ℤ) = ↑(u % d) + (d : ℤ) * ↑(u / d) := by
    exact_mod_cast (Nat.mod_add_div u d).symm
  have hk := Int.dvd_sub (hu k) (dvd_mul_of_dvd_left (hd.2 k) (↑(u / d) : ℤ))
  convert hk using 1
  rw [hc]
  ring

/-- A single multiplier clears every coordinate. The hypothesis gives a
possibly different small multiplier for each binary sum of the rows. -/
theorem exists_common_clearer {ι β : Type*} [Fintype ι]
    (V : ι → β → ℤ) (D : ℕ) (hD : 0 < D) (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ b : ι → Bool, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ∧
      ∀ k, (D : ℤ) ∣ (m : ℤ) * (∑ i, if b i then V i k else 0)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ 2 ∧
      ∀ i k, (D : ℤ) ∣ (m : ℤ) * V i k := by
  classical
  choose a ha hb hc using h
  choose d hd hclear hmin using fun i ↦ siegel_min_clearer (V i) D hD
  let L := Finset.univ.lcm d
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'
  let N := Fintype.card (ι → Bool)
  let W := ∏ b, a b
  have hW : 0 < W := Finset.prod_pos fun i _ ↦ ha i
  have hbit (i : ι) (b : ι → Bool) : d i ∣ a b * a (siegel_flip i b) := by
    apply hmin
    intro k
    let f (b : ι → Bool) := ∑ j, if b j then V j k else 0
    have hdif : f b - f (siegel_flip i b) = if b i then V i k else -V i k := by
      dsimp only [f]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · cases hbi : b i <;> simp [siegel_flip, hbi]
      · intro j _ hji
        simp [siegel_flip, hji]
      · simp
    have h₁ : (D : ℤ) ∣ ↑(a b * a (siegel_flip i b)) * f b := by
      rw [Nat.cast_mul, mul_comm, ← mul_assoc]
      exact dvd_mul_of_dvd_left (by simpa [f, mul_comm] using hc b k) _
    have h₂ : (D : ℤ) ∣ ↑(a b * a (siegel_flip i b)) * f (siegel_flip i b) := by
      rw [Nat.cast_mul, mul_assoc]
      exact dvd_mul_of_dvd_right (hc (siegel_flip i b) k) _
    have hh := Int.dvd_sub h₁ h₂
    rw [← mul_sub, hdif] at hh
    cases hbi : b i <;> simpa [hbi] using hh
  have hp (i : ι) : d i ^ N ∣ W ^ 2 := by
    have hz := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
      (fun _ : ι → Bool ↦ d i) (fun b ↦ a b * a (siegel_flip i b)) (fun b _ ↦ hbit i b)
    rw [Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
      Equiv.prod_comp (siegel_flip i) a] at hz
    simpa only [N, W, sq] using hz
  have hpow : L ^ N ∣ W ^ 2 := siegel_lcm_pow_dvd _ _ hd _ _ (by positivity) hp
  have hW' : (W : ℝ) ≤ B ^ N := by
    unfold W N
    rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ Nat.cast_nonneg (α := ℝ) (a i))
      (fun i _ ↦ hb i)
  refine ⟨L, Nat.pos_of_ne_zero hL, ?_, ?_⟩
  · have hN : N ≠ 0 := Fintype.card_ne_zero
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg L) (by positivity) hN).mp
    calc
      (L : ℝ) ^ N ≤ (W : ℝ) ^ 2 := by exact_mod_cast Nat.le_of_dvd (by positivity) hpow
      _ ≤ (B ^ N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW' 2
      _ = (B ^ 2) ^ N := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i k
    have hdL : (d i : ℤ) ∣ (L : ℤ) := by
      exact_mod_cast (show d i ∣ L from Finset.dvd_lcm (Finset.mem_univ i))
    exact (hclear i k).trans (mul_dvd_mul_right hdL _)

end CommonClearer

end Ruzsa




