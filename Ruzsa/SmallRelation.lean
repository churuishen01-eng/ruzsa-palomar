module

public import Ruzsa.Control
public import Ruzsa.Siegel

@[expose] public section

/-!
# From bounded degree to bounded coefficient height

A given polynomial relation and its shifts supply independent null vectors
for a finite system. The small integral kernel theorem bounds a second
relation. Prefix control then makes this relation exact.
-/

noncomputable section
namespace Ruzsa

open Polynomial

private def relPoly {D : ℕ} (a : Fin D → ℤ) : ℤ[X] :=
  ∑ j : Fin D, Polynomial.C (a j) * Polynomial.X ^ j.val

private theorem relPoly_coeff {D : ℕ} (a : Fin D → ℤ) (j : Fin D) :
    (relPoly a).coeff j.val = a j := by
  unfold relPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro k _ hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
    exact fun h ↦ hne (Fin.ext h.symm)

private theorem relPoly_high {D : ℕ} (a : Fin D → ℤ) (k : ℕ) (hk : D ≤ k) :
    (relPoly a).coeff k = 0 := by
  unfold relPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro j _
  exact (Polynomial.coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (by omega))

private theorem relPoly_recover {D : ℕ} (p : ℤ[X]) (hp : p.natDegree < D) :
    relPoly (D := D) (fun j ↦ p.coeff j.val) = p := by
  ext k
  by_cases hk : k < D
  · exact relPoly_coeff _ ⟨k, hk⟩
  · rw [relPoly_high _ _ (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem relPoly_ps {D : ℕ} (a : Fin D → ℤ) :
    (relPoly a : PowerSeries ℤ) =
      ∑ j : Fin D, (a j : PowerSeries ℤ) * PowerSeries.X ^ j.val := by
  have hC (b : ℤ) : PowerSeries.C b = (b : PowerSeries ℤ) := by
    simpa only [Int.cast_id] using (map_intCast (PowerSeries.C (R := ℤ)) b)
  change Polynomial.coeToPowerSeries.ringHom (relPoly a) = _
  rw [relPoly, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, hC]

private theorem relPoly_relation {I : Type} [Fintype I] {D : ℕ}
    (f : I → PowerSeries ℤ) (a : I × Fin D → ℤ) :
    (∑ j : I × Fin D, (a j : PowerSeries ℤ) * (PowerSeries.X ^ j.2.val * f j.1)) =
      ∑ i, (relPoly (fun j : Fin D ↦ a (i,j)) : PowerSeries ℤ) * f i := by
  rw [Fintype.sum_prod_type]
  simp only [relPoly_ps, Finset.sum_mul, mul_assoc]

private def relShift {I : Type} (R : ℕ) (P : I → ℤ[X]) (j : Fin R)
    (k : I × Fin (2*R+1)) : ℤ :=
  (P k.1 * Polynomial.X ^ j.val).coeff k.2.val

private theorem relShift_independent {I : Type} (R : ℕ) (P : I → ℤ[X]) (i₀ : I)
    (hne : P i₀ ≠ 0) (hdeg : (P i₀).natDegree ≤ R) :
    LinearIndependent ℚ
      (fun j : Fin R ↦ fun k : I × Fin (2*R+1) ↦ (relShift R P j k : ℚ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hne'
  let s := Finset.univ.filter (fun t ↦ c t ≠ 0)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s Fin.val hs
  let k : Fin (2*R+1) := ⟨(P i₀).natDegree + m.val, by omega⟩
  have hh := congrFun hc (i₀, k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)] at hh
  · have htop : relShift R P m (i₀,k) = (P i₀).leadingCoeff := by
      exact (Polynomial.coeff_mul_X_pow (P i₀) _ _).trans Polynomial.coeff_natDegree
    rw [htop] at hh
    exact mul_ne_zero (Finset.mem_filter.mp hm).2
      (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)) hh
  · intro l _ hl
    by_cases hcl : c l = 0
    · rw [hcl, zero_mul]
    have hle := hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩)
    have hlt : l.val < m.val := lt_of_le_of_ne hle (fun h ↦ hl (Fin.ext h))
    have hz : relShift R P l (i₀,k) = 0 := by
      unfold relShift
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_mul_X_pow _ hne]
      exact Nat.add_lt_add_left hlt _
    rw [hz, Int.cast_zero, mul_zero]

private theorem relShift_zero {I : Type} [Fintype I] (R : ℕ) (P : I → ℤ[X])
    (hdeg : ∀ i, (P i).natDegree ≤ R) (f : I → PowerSeries ℤ)
    (hrel : ∑ i, (P i : PowerSeries ℤ) * f i = 0) (j : Fin R) :
    (∑ k : I × Fin (2*R+1), (relShift R P j k : PowerSeries ℤ) *
      (PowerSeries.X ^ k.2.val * f k.1)) = 0 := by
  rw [relPoly_relation]
  have hrec (i : I) :
      relPoly (fun k : Fin (2*R+1) ↦ relShift R P j (i,k)) = P i * Polynomial.X ^ j.val := by
    have hd : (P i * Polynomial.X ^ j.val).natDegree < 2*R+1 := by
      apply lt_of_le_of_lt (Polynomial.natDegree_mul_le (p := P i)
        (q := Polynomial.X ^ j.val))
      rw [Polynomial.natDegree_X_pow]
      have := hdeg i
      omega
    exact relPoly_recover (P i * Polynomial.X ^ j.val) hd
  calc
    _ = PowerSeries.X ^ j.val * ∑ i, (P i : PowerSeries ℤ) * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hrec, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    _ = 0 := by rw [hrel, mul_zero]


private theorem relJet_double {g u : PowerSeries ℤ} {R : ℕ} (h : ShortJet g R u) :
    ShortJet g (2*R) u := by
  obtain ⟨d, hd, c, hc, he⟩ := h
  exact ⟨d, by omega, c, fun i ↦ (hc i).trans (by omega), he⟩

/-- Replace an arbitrary nonzero polynomial relation on a fixed list of short jets
by one whose coefficients are all exponentially bounded in the degree cutoff. -/
theorem small_relation_on_jets (g : PowerSeries ℤ) (hc : Controlled g)
    (I : Type) [Fintype I] :
    ∃ B : ℕ, ∀ R : ℕ, 1 ≤ R → ∀ f : I → PowerSeries ℤ, (∀ i, ShortJet g R (f i)) →
    ∀ (P : I → ℤ[X]) (i₀ : I), P i₀ ≠ 0 → (∀ i, (P i).natDegree ≤ R) →
    (∑ i, (P i : PowerSeries ℤ) * f i) = 0 →
    ∃ Q : I → ℤ[X], (∃ i, Q i ≠ 0) ∧
      (∀ i k, |((Q i).coeff k : ℝ)| ≤ Real.exp ((B : ℝ) * R)) ∧
      (∑ i, (Q i : PowerSeries ℤ) * f i) = 0 := by
  classical
  obtain ⟨⟨K, hctrl⟩, hbound⟩ := hc
  obtain ⟨M, hM⟩ := hbound K
  let C := 3 * Fintype.card I + 2 * M
  refine ⟨2*C*C, ?_⟩
  intro R hR f hf P i₀ hne hdeg hrel
  let J := I × Fin (2*R+1)
  let U : J → PowerSeries ℤ := fun j ↦ f j.1
  let d : J → ℕ := fun j ↦ j.2.val
  let A : Matrix (Fin (K*(2*R))) J ℤ :=
    Matrix.of fun n j ↦ PowerSeries.coeff n.val (PowerSeries.X ^ d j * U j)
  have hR' : 1 ≤ 2*R := by omega
  have hU (j : J) : ShortJet g (2*R) (U j) := relJet_double (hf j.1)
  have hd (j : J) : d j ≤ 2*R := Nat.le_of_lt_succ j.2.isLt
  have hcard : Fintype.card J ≤ C * R := by
    simp only [J, Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ Fintype.card I * (3*R) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * Fintype.card I * R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C; omega)
  have hA (n : Fin (K*(2*R))) (j : J) :
      |(A n j : ℝ)| ≤ Real.exp ((C : ℝ) * R) := by
    refine (hM hR' (U j) (hU j) (d j) (hd j) n.val n.isLt).trans (Real.exp_le_exp.mpr ?_)
    have hz : M * (2*R) ≤ C * R := by
      rw [← Nat.mul_assoc, Nat.mul_comm M 2]
      exact Nat.mul_le_mul_right _ (by unfold C; omega)
    exact_mod_cast hz
  have hker (l : Fin R) :
      (A.map (fun z : ℤ => (z : ℚ))).mulVec (fun j : J ↦ (relShift R P l j : ℚ)) = 0 := by
    funext n
    rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply]
    have he := congrArg (PowerSeries.coeff n.val) (relShift_zero R P hdeg f hrel l)
    simp only [map_sum, PowerSeries.coeff_intCast_mul, Int.cast_id, map_zero] at he
    have he' : ∑ j : J, A n j * relShift R P l j = 0 := by
      simpa only [A, Matrix.of_apply, J, d, U, mul_comm] using he
    change ∑ j : J, (A n j : ℚ) * (relShift R P l j : ℚ) = 0
    exact_mod_cast he'
  obtain ⟨t, ht, hzero, hsize⟩ := exists_small_int_kernel_of_independent A R C hR hcard _
    (relShift_independent R P i₀ hne (hdeg i₀)) hker hA
  refine ⟨fun i ↦ relPoly (fun j : Fin (2*R+1) ↦ t (i,j)), ?_, ?_, ?_⟩
  · by_contra! hall
    apply ht
    funext ⟨i,j⟩
    have he := congrArg (fun p : ℤ[X] ↦ p.coeff j.val) (hall i)
    change t (i,j) = 0
    simpa only [relPoly_coeff, Polynomial.coeff_zero] using he
  · intro i k
    by_cases hk : k < 2*R+1
    · rw [show k = (⟨k,hk⟩ : Fin (2*R+1)).val from rfl,
        relPoly_coeff _ (⟨k,hk⟩ : Fin (2*R+1))]
      exact hsize (i, ⟨k,hk⟩)
    · rw [relPoly_high _ k (by omega), Int.cast_zero, abs_zero]
      exact (Real.exp_pos _).le
  · rw [← relPoly_relation f t]
    apply hctrl hR' U hU d hd t
    intro n hn
    have he := congrFun hzero ⟨n,hn⟩
    rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at he
    simpa only [A, Matrix.of_apply, mul_comm] using he


/-- A small denominator for a short jet in a fixed independent list.
The unbounded input relation serves only as a degree certificate. -/
theorem small_relation {r : ℕ} (g : PowerSeries ℤ) (hc : Controlled g)
    (Y : Fin r → PowerSeries ℤ) (hi : RowIndep Y) :
    ∃ B : ℕ, ∀ R : ℕ, 1 ≤ R → (∀ i, ShortJet g R (Y i)) →
      ∀ u, ShortJet g R u →
      ∀ (H : ℤ[X]) (W : Fin r → ℤ[X]), H ≠ 0 → H.natDegree ≤ R →
      (∀ i, (W i).natDegree ≤ R) →
      (H : PowerSeries ℤ)*u = ∑ i, (W i : PowerSeries ℤ)*Y i →
      ∃ (V : ℤ[X]) (P : Fin r → ℤ[X]), V ≠ 0 ∧
        (V.leadingCoeff.natAbs : ℝ) ≤ Real.exp ((B : ℝ) * R) ∧
        (V : PowerSeries ℤ)*u = ∑ i, (P i : PowerSeries ℤ)*Y i := by
  classical
  obtain ⟨B, hB⟩ := small_relation_on_jets g hc (Option (Fin r))
  refine ⟨B, ?_⟩
  intro R hR hY u hu H W hne hdeg hW hrel
  let f : Option (Fin r) → PowerSeries ℤ := fun o ↦ o.elim u Y
  let A : Option (Fin r) → ℤ[X] := fun o ↦ o.elim H (fun i ↦ -W i)
  have hf (o) : ShortJet g R (f o) := by
    cases o with
    | none => exact hu
    | some i => exact hY i
  have hA (o) : (A o).natDegree ≤ R := by
    cases o with
    | none => exact hdeg
    | some i => simpa [A] using hW i
  have he : (∑ i, (A i : PowerSeries ℤ) * f i) = 0 := by
    rw [Fintype.sum_option]
    change (H : PowerSeries ℤ)*u + (∑ i, ((-W i : ℤ[X]) : PowerSeries ℤ)*Y i) = 0
    simp only [Polynomial.coe_neg, neg_mul, Finset.sum_neg_distrib, hrel, add_neg_cancel]
  obtain ⟨Q, hQ, hb, hz⟩ := hB R hR f hf A none hne hA he
  rw [Fintype.sum_option] at hz
  change (Q none : PowerSeries ℤ)*u + (∑ i, (Q (some i) : PowerSeries ℤ)*Y i) = 0 at hz
  refine ⟨Q none, fun i ↦ -Q (some i), ?_, ?_, ?_⟩
  · intro hzero
    have hsum : (∑ i, (Q (some i) : PowerSeries ℤ)*Y i) = 0 := by simpa [hzero] using hz
    obtain ⟨o, ho⟩ := hQ
    cases o with
    | none => exact ho hzero
    | some i => exact ho (hi (fun j ↦ Q (some j)) hsum i)
  · rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    exact hb none (Q none).natDegree
  · simp only [Polynomial.coe_neg, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hz

end Ruzsa


