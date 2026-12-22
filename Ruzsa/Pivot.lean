module

public import Ruzsa.Content
public import Ruzsa.PeakDefs

@[expose] public section

/-! A bounded block of translated divided derivatives with a common denominator prime to p. -/

noncomputable section
namespace Ruzsa

open Polynomial Matrix

section Platform

/-- The constant polynomial attached to an integer prime is prime. -/
private theorem pivot_prime_C (p : ℕ) [Fact p.Prime] :
    Prime (C (p : ℤ) : ℤ[X]) :=
  Polynomial.prime_C_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))

private theorem pivot_not_dvd (p : ℕ) (b : ℤ[X]) :
    ¬(C (p : ℤ) ∣ b) ↔ ∃ j, ¬(p : ℤ) ∣ b.coeff j := by
  rw [C_dvd_iff_dvd_coeff, not_forall]

/-- Cramer in row notation, including singular matrices. -/
private theorem pivot_cramer {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ[X])
    (v : Fin r → ℤ[X]) (l : Fin r) :
    W.det * v l = ∑ i, (W.updateRow i v).det * W i l := by
  have h := congrFun (Matrix.mulVec_cramer Wᵀ v) l
  simpa only [Matrix.det_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.cramer_transpose_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm

private def pivotMat {r : ℕ} (W : ℕ → Fin r → ℤ[X]) (k : Fin r → ℕ) :=
  Matrix.of fun i j => W (k i) j

private theorem pivotMat_update {r : ℕ} (W : ℕ → Fin r → ℤ[X]) (k : Fin r → ℕ)
    (i : Fin r) (j : ℕ) :
    (pivotMat W k).updateRow i (W j) = pivotMat W (Function.update k i j) := by
  ext a b
  simp only [Matrix.updateRow_apply, pivotMat, Matrix.of_apply]
  by_cases h : a = i <;> simp [h]

/-- Across each bad block the common p-divisibility of all full minors decreases. -/
private theorem pivot_descent {r : ℕ} (p : ℕ) (W : ℕ → Fin r → ℤ[X])
    (n a : ℕ) (k : Fin r → ℕ) (hk : ∀ i, k i ≤ a*p)
    (hw : ¬ C (p : ℤ) ^ (n+1) ∣ (pivotMat W k).det) :
    ∃ m t : ℕ, a ≤ m ∧ m ≤ a+n ∧
      ∃ l : Fin r → ℕ, (∀ i, l i ≤ m*p) ∧
        (¬ C (p : ℤ) ^ (t+1) ∣ (pivotMat W l).det) ∧
        ∀ u : Fin r → ℕ, (∀ i, u i ≤ (m+1)*p) →
            C (p : ℤ) ^ t ∣ (pivotMat W u).det := by
  induction n generalizing a k with
  | zero =>
    exact ⟨a, 0, le_rfl, le_rfl, k, hk, hw, fun u _ => by simp⟩
  | succ n ih =>
    by_cases hgood : ∀ u : Fin r → ℕ, (∀ i, u i ≤ (a+1)*p) →
          C (p : ℤ) ^ (n+1) ∣ (pivotMat W u).det
    · exact ⟨a, n+1, le_rfl, Nat.le_add_right _ _, k, hk, hw, hgood⟩
    · push Not at hgood
      obtain ⟨u, hu, hn⟩ := hgood
      obtain ⟨m,t,h1,h2,rest⟩ := ih (a+1) u hu hn
      exact ⟨m, t, by omega, by omega, rest⟩

private theorem pivot_init {r : ℕ} (W : ℕ → Fin r → ℤ[X]) (H : ℤ[X])
    (hinit : ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then H else 0) = ∑ j : Fin r, c j * W j.val l) :
    (pivotMat W Fin.val).det ∣ H ^ r := by
  choose c hc using hinit
  let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of c
  have he : A * pivotMat W Fin.val = H • (1 : Matrix (Fin r) (Fin r) ℤ[X]) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, A, pivotMat, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact (hc i j).symm
  apply_fun Matrix.det at he
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at he
  exact ⟨A.det, he.symm.trans (mul_comm ..)⟩

private theorem pivot_initial_power {p r d L : ℕ} [Fact p.Prime]
    (Q : ℤ[X]) (hd : d ≠ 0) (hq : ¬(p : ℤ) ∣ Q.leadingCoeff) :
    ¬ C (p : ℤ) ^ (r * padicValNat p d + 1) ∣ (C (d : ℤ) * Q ^ L) ^ r := by
  intro h
  rw [mul_pow] at h
  have hq' : ¬C (p : ℤ) ∣ Q := fun h0 =>
    hq ((C_dvd_iff_dvd_coeff _ _).mp h0 Q.natDegree)
  have hdv := (pivot_prime_C p).pow_dvd_of_dvd_mul_right _
    (fun hx => hq' ((pivot_prime_C p).dvd_of_dvd_pow
      ((pivot_prime_C p).dvd_of_dvd_pow hx))) h
  rw [← C_pow, ← C_pow, C_dvd_iff_dvd_coeff] at hdv
  have hh := hdv 0
  simp only [coeff_C_zero] at hh
  have hh' : p ^ (r * padicValNat p d + 1) ∣ d ^ r := by exact_mod_cast hh
  apply (multiplicity_dvd_iff_le (pow_ne_zero r hd)).mp at hh'
  rw [Nat.multiplicity_pow, ← Nat.padicValNat_def] at hh'
  exact (Nat.not_succ_le_self _ hh')

/-- A common denominator can be chosen for a block of p consecutive new rows. -/
theorem platform (p r L d : ℕ) [Fact p.Prime] (Q : ℤ[X]) (W : ℕ → Fin r → ℤ[X])
    (hr : r ≤ p) (hd : d ≠ 0) (hq : ¬ (p : ℤ) ∣ Q.leadingCoeff)
    (hL : (padicValNat p d + 1) * p * (r + 2) ≤ L)
    (hinit : ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then C (d : ℤ) * Q ^ L else 0) = ∑ j : Fin r, c j * W j.val l) :
    ∃ m : ℕ, 1 ≤ m ∧ (m+1)*p ≤ L ∧
      ∃ k : Fin r → ℕ, (∀ i, k i ≤ m*p) ∧
        Matrix.det (Matrix.of fun i j => W (k i) j) ≠ 0 ∧
        ∃ b : ℤ[X], (∃ h, ¬(p:ℤ) ∣ b.coeff h) ∧
          ∀ j ≤ (m+1)*p, ∃ a : Fin r → ℤ[X],
            ∀ l, b * W j l = ∑ i, a i * W (k i) l := by
  have h0 := pivot_init W _ hinit
  have hx : ¬ C (p : ℤ) ^ (r * padicValNat p d + 1) ∣ (pivotMat W Fin.val).det :=
    fun h => pivot_initial_power Q hd hq (h.trans h0)
  obtain ⟨m,t,hm,hmb,k,hk,hnd,hall⟩ := pivot_descent p W _ 1 Fin.val
    (fun i => by simpa using (le_trans i.isLt.le hr)) hx
  have hmL : (m+1)*p ≤ L := by
    calc
      _ ≤ (1 + r * padicValNat p d + 1) * p :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hmb 1)
      _ ≤ (padicValNat p d + 1) * p * (r + 2) := by nlinarith
      _ ≤ L := hL
  have hkw : ∀ i, k i ≤ (m+1)*p :=
    fun i => le_trans (hk i) (Nat.mul_le_mul_right p (Nat.le_succ m))
  obtain ⟨b,hb⟩ := hall k hkw
  have hbn : ¬ C (p : ℤ) ∣ b := by
    intro h
    apply hnd
    rw [hb, pow_succ]
    exact mul_dvd_mul (dvd_refl _) h
  have hdet : (pivotMat W k).det ≠ 0 :=
    fun h => hnd (by rw [h]; exact dvd_zero _)
  refine ⟨m,hm,hmL,k,hk,hdet,b,(pivot_not_dvd p b).mp hbn,?_⟩
  intro j hj
  have hu (i : Fin r) :
      C (p : ℤ) ^ t ∣ ((pivotMat W k).updateRow i (W j)).det := by
    rw [pivotMat_update]
    apply hall
    intro l
    by_cases h : l = i
    · simpa [h] using hj
    · simpa [h] using hkw l
  choose a ha using hu
  refine ⟨a, fun l => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero t (pivot_prime_C p).ne_zero)
  rw [← mul_assoc, ← hb, pivot_cramer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i, mul_assoc]
  rfl

end Platform

section Series

private theorem pivot_coe_sum {r : ℕ} (a : Fin r → ℤ[X]) :
    ((∑ i, a i : ℤ[X]) : PowerSeries ℤ) =
      ∑ i, (a i : PowerSeries ℤ) := by
  exact map_sum (Polynomial.coeToPowerSeries.ringHom : ℤ[X] →+* PowerSeries ℤ) a _

private theorem pivot_mulRows {r : ℕ} (H : ℤ[X]) (W : Fin r → Fin r → ℤ[X])
    (Y B : Fin r → PowerSeries ℤ)
    (hW : ∀ i, (H : PowerSeries ℤ) * B i = ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (a : Fin r → ℤ[X]) :
    (H : PowerSeries ℤ) * (∑ i, (a i : PowerSeries ℤ) * B i) =
      ∑ j, ((∑ i, a i * W i j : ℤ[X]) : PowerSeries ℤ) * Y j := by
  calc
    _ = ∑ i, (a i : PowerSeries ℤ) * ((H : PowerSeries ℤ) * B i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm ..)
    _ = ∑ i, ∑ j, (a i : PowerSeries ℤ) * ((W i j : PowerSeries ℤ) * Y j) := by
      simp_rw [hW, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [pivot_coe_sum, Finset.sum_mul, Polynomial.coe_mul, mul_assoc]

/-- The polynomial row relations give the same denominator for formal series. -/
theorem platform_base (p r L d : ℕ) [Fact p.Prime] (Q : ℤ[X]) (W : ℕ → Fin r → ℤ[X])
    (g : PowerSeries ℤ) (Y : Fin r → PowerSeries ℤ)
    (hr : r ≤ p) (hd : d ≠ 0) (hq : ¬ (p : ℤ) ∣ Q.leadingCoeff)
    (hL : (padicValNat p d + 1) * p * (r + 2) ≤ L)
    (hinit : ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then C (d : ℤ) * Q ^ L else 0) = ∑ j : Fin r, c j * W j.val l)
    (hW : ∀ j ≤ L, ((C (d : ℤ) * Q ^ L : ℤ[X]) : PowerSeries ℤ) * bop j g =
      ∑ l, (W j l : PowerSeries ℤ) * Y l) :
    ∃ m : ℕ, 1 ≤ m ∧ (m+1)*p ≤ L ∧
      ∃ k : Fin r → ℕ, (∀ i, k i ≤ m*p) ∧
        Matrix.det (Matrix.of fun i j => W (k i) j) ≠ 0 ∧
        ∀ j ≤ (m+1)*p, PeakBase p (fun i => bop (k i) g) (bop j g) := by
  obtain ⟨m,hm,hmp,k,hk,hdet,b,hb,hrw⟩ := platform p r L d Q W hr hd hq hL hinit
  refine ⟨m,hm,hmp,k,hk,hdet,?_⟩
  intro j hj
  obtain ⟨a,ha⟩ := hrw j hj
  refine ⟨b,hb,a,?_⟩
  let H : ℤ[X] := C (d : ℤ) * Q ^ L
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at hq
  have hH : (H : PowerSeries ℤ) ≠ 0 :=
    mt Polynomial.coe_eq_zero_iff.mp
      (mul_ne_zero (C_ne_zero.mpr (Int.ofNat_ne_zero.mpr hd)) (pow_ne_zero L hQ))
  have hk' : ∀ i, k i ≤ L :=
    fun i => le_trans (hk i) (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ m)) hmp)
  apply mul_left_cancel₀ hH
  rw [pivot_mulRows H (fun i => W (k i)) Y (fun i => bop (k i) g)
      (fun i => hW (k i) (hk' i)) a]
  rw [mul_left_comm]
  change (b : PowerSeries ℤ) * (((C (d : ℤ) * Q ^ L : ℤ[X]) : PowerSeries ℤ) * bop j g) = _
  rw [hW j (hj.trans hmp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc, ← Polynomial.coe_mul, ha l]

private theorem pivot_independent {r : ℕ} (H : ℤ[X]) (W : Fin r → Fin r → ℤ[X])
    (Y B : Fin r → PowerSeries ℤ)
    (hY : ∀ P : Fin r → ℤ[X], (∑ i, (P i : PowerSeries ℤ) * Y i) = 0 → ∀ i, P i = 0)
    (hW : ∀ i, (H : PowerSeries ℤ) * B i = ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (hdet : Matrix.det (Matrix.of fun i j => W i j) ≠ 0)
    (u v : Fin r → ℤ[X])
    (huv : (∑ i, (u i : PowerSeries ℤ) * B i) = ∑ i, (v i : PowerSeries ℤ) * B i) :
    u = v := by
  let M : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
  apply Matrix.mulVec_injective_of_det_ne_zero (M := Mᵀ) (by rw [det_transpose]; exact hdet)
  have ht := congrArg (fun x => (H : PowerSeries ℤ) * x) huv
  rw [pivot_mulRows H W Y B hW u, pivot_mulRows H W Y B hW v] at ht
  have hz : ∀ j, (∑ i, u i * W i j) - ∑ i, v i * W i j = 0 := by
    apply hY (fun j => (∑ i, u i * W i j) - ∑ i, v i * W i j)
    simp only [Polynomial.coe_sub, sub_mul, Finset.sum_sub_distrib, ht, sub_self]
  funext j
  simpa only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, Matrix.of_apply,
    mul_comm] using sub_eq_zero.mp (hz j)

end Series

section Peak

open Finset.HasAntidiagonal

private theorem pivot_peak_mul {p m n : ℕ} [Fact p.Prime] {u v : PowerSeries ℤ}
    (hu : PeakAt p m u) (hv : PeakAt p n v) :
    PeakAt p (m+n) (u*v) := by
  have term (ij : ℕ × ℕ) (h : m < ij.1 ∨ n < ij.2) :
      (p:ℤ) ∣ PowerSeries.coeff ij.1 u * PowerSeries.coeff ij.2 v := by
    rcases h with h|h
    · exact dvd_mul_of_dvd_left (hu.2 _ h) _
    · exact dvd_mul_of_dvd_right (hv.2 _ h) _
  constructor
  · rw [PowerSeries.coeff_mul]
    have hmn : (m,n) ∈ antidiagonal (m+n) := mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmn]
    have hs : (p:ℤ) ∣ ∑ ij ∈ (antidiagonal (m+n)).erase (m,n),
        PowerSeries.coeff ij.1 u * PowerSeries.coeff ij.2 v := by
      apply Finset.dvd_sum
      intro ij hij
      obtain ⟨hne,hij⟩ := Finset.mem_erase.mp hij
      have hh := mem_antidiagonal.mp hij
      apply term
      by_contra! h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [dvd_add_left hs]
    exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_mul hu.1 hv.1
  · intro i hi
    rw [PowerSeries.coeff_mul]
    apply Finset.dvd_sum
    intro ij hij
    have hh := mem_antidiagonal.mp hij
    exact term ij (by omega)

private theorem pivot_poly_peak {p : ℕ} {P : ℤ[X]} (hP : ¬ C (p:ℤ) ∣ P) :
    ∃ k : ℕ, PeakAt p k (P : PowerSeries ℤ) := by
  obtain ⟨i,hi⟩ := (pivot_not_dvd p P).mp hP
  let F (j : ℕ) := ¬(p:ℤ) ∣ P.coeff j
  have hle : i ≤ P.natDegree := by
    by_contra! hh
    exact hi (by rw [coeff_eq_zero_of_natDegree_lt hh]; exact dvd_zero _)
  let _ : DecidablePred F := fun j => Classical.propDecidable (F j)
  refine ⟨Nat.findGreatest F P.natDegree, ?_, ?_⟩
  · rw [Polynomial.coeff_coe]
    exact Nat.findGreatest_spec (P := F) hle hi
  · intro j hj
    rw [Polynomial.coeff_coe]
    by_cases h : j ≤ P.natDegree
    · exact not_not.mp (Nat.findGreatest_is_greatest hj h)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j)]
      exact dvd_zero _

private theorem pivot_poly_lead {p : ℕ} {P : ℤ[X]} (hP : ¬(p:ℤ) ∣ P.leadingCoeff) :
    PeakAt p P.natDegree (P : PowerSeries ℤ) := by
  constructor
  · simpa only [Polynomial.coeff_coe, Polynomial.coeff_natDegree]
  · intro j hj
    rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hj]
    exact dvd_zero _

private theorem pivot_raised_tail {p D : ℕ} {P : ℤ[X]} {u : PowerSeries ℤ}
    (hP : P.natDegree ≤ D) (hu : ∀ j ≥ p, (p:ℤ) ∣ PowerSeries.coeff j u)
    (n : ℕ) (hn : n > p+D) :
    (p:ℤ) ∣ PowerSeries.coeff n ((P : PowerSeries ℤ) * u) := by
  rw [PowerSeries.coeff_mul]
  apply Finset.dvd_sum
  intro ij hij
  have hh := mem_antidiagonal.mp hij
  rw [Polynomial.coeff_coe]
  by_cases h : p ≤ ij.2
  · exact dvd_mul_of_dvd_right (hu ij.2 h) _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < ij.1), zero_mul]
    exact dvd_zero _

private theorem pivot_extract_aux {p n : ℕ} {P : ℤ[X]}
    (h : ¬ C (p:ℤ) ^ (n+1) ∣ P) :
    ∃ k : ℕ, ∃ R : ℤ[X], P = C (p:ℤ) ^ k * R ∧ ¬ C (p:ℤ) ∣ R := by
  induction n with
  | zero =>
    exact ⟨0, P, by simp, by simpa using h⟩
  | succ n ih =>
    by_cases hh : C (p:ℤ) ^ (n+1) ∣ P
    · obtain ⟨R,hR⟩ := hh
      refine ⟨n+1, R, hR, fun hd => h ?_⟩
      rw [hR, pow_succ]
      exact mul_dvd_mul (dvd_refl _) hd
    · exact ih hh

private theorem pivot_extract {p : ℕ} [Fact p.Prime] {P : ℤ[X]} (hP : P ≠ 0) :
    ∃ k : ℕ, ∃ R : ℤ[X], P = C (p:ℤ) ^ k * R ∧ ¬ C (p:ℤ) ∣ R := by
  apply pivot_extract_aux (n := P.leadingCoeff.natAbs.factorization p)
  intro h
  rw [← C_pow, C_dvd_iff_dvd_coeff] at h
  have hh := Int.natAbs_dvd_natAbs.mpr (h P.natDegree)
  rw [coeff_natDegree, Int.natAbs_pow, Int.natAbs_natCast] at hh
  have hp : p.Prime := Fact.out
  have hn : P.leadingCoeff.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization hn).mp hh)

private theorem pivot_replaced_degree {r D : ℕ}
    (M : Matrix (Fin r) (Fin r) ℤ[X]) (P : Fin r → ℤ[X])
    (d : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ D)
    (hP : ∀ i, (P i).natDegree ≤ d) (i : Fin r) :
    (M.updateRow i P).det.natDegree ≤ d + r*D := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin r, ((if j = σ.symm i then d else 0) + D) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Matrix.updateRow_apply, Equiv.eq_symm_apply]
      split_ifs
      · exact (hP _).trans (Nat.le_add_right _ _)
      · simpa using hM (σ j) j
    _ = d + r*D := by simp [Finset.sum_add_distrib]

end Peak

section PeakBound

private theorem pivot_scale_sum {r : ℕ} (a : ℤ[X]) (P : Fin r → ℤ[X])
    (Y : Fin r → PowerSeries ℤ) :
    (a : PowerSeries ℤ) * (∑ i, (P i : PowerSeries ℤ) * Y i) =
      ∑ i, ((a * P i : ℤ[X]) : PowerSeries ℤ) * Y i := by
  simp_rw [Finset.mul_sum, Polynomial.coe_mul, mul_assoc]

private theorem pivot_evaluation {r : ℕ} (u : PowerSeries ℤ)
    (Y B : Fin r → PowerSeries ℤ)
    (W : Fin r → Fin r → ℤ[X]) (H : ℤ[X])
    (hW : ∀ i, (H : PowerSeries ℤ) * B i = ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (c : ℤ) (q : ℤ[X]) (P : Fin r → ℤ[X])
    (ht : (c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
        ∑ i, (P i : PowerSeries ℤ) * Y i) :
    let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
    ((C c * A.det : ℤ[X]) : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
      ∑ i, ((H * (A.updateRow i P).det : ℤ[X]) : PowerSeries ℤ) * B i := by
  let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
  let h := fun i => (A.updateRow i P).det
  change ((C c * A.det : ℤ[X]) : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
      ∑ i, ((H * h i : ℤ[X]) : PowerSeries ℤ) * B i
  rw [← pivot_scale_sum H h B, pivot_mulRows H W Y B hW h]
  have hc : ((C c : ℤ[X]) : PowerSeries ℤ) = (c : PowerSeries ℤ) := by
    rw [Polynomial.coe_C]
    exact map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) c
  rw [Polynomial.coe_mul, hc]
  calc
    _ = (A.det : PowerSeries ℤ) * ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u) := by ring
    _ = _ := by
      rw [ht, pivot_scale_sum A.det P Y]
      apply Finset.sum_congr rfl
      intro i _
      rw [pivot_cramer]
      rfl

/-- Cancel exactly the local content, without changing the top degree of q modulo p. -/
private theorem pivot_cancel_power {p r d : ℕ} [Fact p.Prime]
    (u : PowerSeries ℤ) (B : Fin r → PowerSeries ℤ)
    (A q : ℤ[X]) (R : Fin r → ℤ[X])
    (hA : A ≠ 0)
    (hR : ∀ i, (R i).natDegree ≤ d)
    (hB : ∀ P Q : Fin r → ℤ[X],
      (∑ i, (P i : PowerSeries ℤ) * B i) = ∑ i, (Q i : PowerSeries ℤ) * B i → P = Q)
    (hbase : PeakBase p B u)
    (ht : (A : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
      ∑ i, (R i : PowerSeries ℤ) * B i) :
    ∃ a : ℤ[X], (¬ C (p:ℤ) ∣ a) ∧
      ∃ V : Fin r → ℤ[X], (∀ i, (V i).natDegree ≤ d) ∧
        (a : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
          ∑ i, (V i : PowerSeries ℤ) * B i := by
  obtain ⟨b,hb,v,hv⟩ := hbase
  obtain ⟨k,a,ha,ha'⟩ := pivot_extract (p := p) hA
  have hm : (fun i => b * R i) = fun i => (A*q) * v i := by
    apply hB
    rw [← pivot_scale_sum b R B, ← pivot_scale_sum (A*q) v B, ← ht, ← hv,
      Polynomial.coe_mul]
    ring
  have hv' (i : Fin r) : C (p:ℤ) ^ k ∣ R i := by
    apply (pivot_prime_C p).pow_dvd_of_dvd_mul_left k ((pivot_not_dvd p b).mpr hb)
    have h := congrFun hm i
    change b * R i = (A * q) * v i at h
    rw [h, ha]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  choose V hV using hv'
  have hne := pow_ne_zero k (pivot_prime_C p).ne_zero
  refine ⟨a, ha', V, fun i => ?_, ?_⟩
  · have h := hR i
    rw [hV i, ← Polynomial.C_pow, natDegree_C_mul (by
      exact pow_ne_zero _ (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).ne_zero)] at h
    exact h
  · apply mul_left_cancel₀ (show ((C (p:ℤ) ^ k : ℤ[X]) : PowerSeries ℤ) ≠ 0 from
      mt Polynomial.coe_eq_zero_iff.mp hne)
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.coe_mul, ← ha, ht,
      pivot_scale_sum (C (p:ℤ)^k) V B]
    simp_rw [hV]

/-- At the relevant pole, a Cramer relation can increase the last surviving index
by at most the degree of the determinant, plus the degree of its common denominator. -/
theorem peak_bound (p r D m : ℕ) [Fact p.Prime]
    (u : PowerSeries ℤ) (Y B : Fin r → PowerSeries ℤ)
    (W : Fin r → Fin r → Polynomial ℤ) (H : Polynomial ℤ)
    (hY : ∀ P : Fin r → Polynomial ℤ,
      (∑ i, (P i : PowerSeries ℤ) * Y i) = 0 → ∀ i, P i = 0)
    (hW : ∀ i, (H : PowerSeries ℤ) * B i =
      ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (hdet : Matrix.det (Matrix.of fun i j => W i j) ≠ 0)
    (hdeg : ∀ i j, (W i j).natDegree ≤ D)
    (hH : H ≠ 0 ∧ H.natDegree ≤ D)
    (hg : ∀ j, ∀ i ≥ p, (p:ℤ) ∣ PowerSeries.coeff i (B j))
    (hu : PeakAt p m u) (htop : PeakTop p Y u) (hbase : PeakBase p B u) :
    m ≤ p + (r+1)*D := by
  obtain ⟨c,q,hc,hq,P,hP,ht⟩ := htop
  let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
  let R (i : Fin r) := H * (A.updateRow i P).det
  have hR (i : Fin r) : (R i).natDegree ≤ q.natDegree + (r+1)*D := by
    apply natDegree_mul_le.trans
    have hx := pivot_replaced_degree A P q.natDegree hdeg hP i
    have hh := hH.2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have ht' := pivot_evaluation u Y B W H hW c q P ht
  obtain ⟨a,ha,V,hV,hUV⟩ := pivot_cancel_power u B (C c * A.det) q R
    (mul_ne_zero (C_ne_zero.mpr hc) hdet) hR
    (pivot_independent H W Y B hY hW hdet) hbase ht'
  obtain ⟨k,hk⟩ := pivot_poly_peak ha
  have hn := (pivot_peak_mul (pivot_peak_mul hk (pivot_poly_lead hq)) hu).1
  by_contra! hl
  apply hn
  rw [hUV, map_sum]
  apply Finset.dvd_sum
  intro i _
  exact pivot_raised_tail (hV i) (hg i) _ (by omega)

end PeakBound

end Ruzsa

