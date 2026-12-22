module

public import Mathlib
public import Ruzsa.RankDet
public import Ruzsa.Primes

@[expose] public section

/-!
A uniform prefix detects all column relations.  Start with a basis of
columns of a finite truncation, then minimize the sum of the sampled row
indices.  Cramer's rule shows that every possible first nonzero index is
one of the sampled indices.  The simultaneous forward shifts force many
such indices if the first one was late.
-/

namespace Ruzsa
open Finset Matrix
namespace RankDet

variable {ι : Type} [Fintype ι] {d M : ℕ}

/-- Restrict a column to the first M rows, with rational coefficients. -/
def trunc (f : ι → ℕ → ℤ) (M : ℕ) (i : ι) (m : Fin M) : ℚ := f i m

/-- Select finitely many columns spanning the same space, and a nonsingular
minor on those columns.  The chosen row indices have minimal total sum. -/
lemma choose_minor (f : ι → ℕ → ℤ) (M : ℕ) :
    ∃ (d : ℕ) (b : Fin d → ι) (n : Fin d → ℕ),
      (∀ i, n i < M) ∧
      Submodule.span ℚ (Set.range (trunc f M ∘ b)) =
        Submodule.span ℚ (Set.range (trunc f M)) ∧
      (sample (fun k i => f (b i) k) n).det ≠ 0 ∧
      Minimal (fun k i => f (b i) k) n := by
  classical
  obtain ⟨α,a,ha,hspan,hlin⟩ := exists_linearIndependent' ℚ (trunc f M)
  let : Finite α := Finite.of_injective a ha
  let : Fintype α := Fintype.ofFinite _
  let d := Fintype.card α
  let e : Fin d ≃ α := (Fintype.equivFin α).symm
  let b := a ∘ e
  have hs : Submodule.span ℚ (Set.range (trunc f M ∘ b)) =
      Submodule.span ℚ (Set.range (trunc f M)) := by
    rw [show trunc f M ∘ b = (trunc f M ∘ a) ∘ e from rfl, e.surjective.range_comp]
    exact hspan
  let A : Matrix (Fin M) (Fin d) ℚ := Matrix.of (fun i j => trunc f M (b j) i)
  have hli : LinearIndependent ℚ A.col := hlin.comp e e.injective
  obtain ⟨β,k,hk,hks,hki⟩ := exists_linearIndependent' ℚ A.row
  let : Finite β := Finite.of_injective k hk
  let : Fintype β := Fintype.ofFinite _
  have hcard : Fintype.card β = d := by
    rw [← finrank_span_eq_card hki, hks, A.finrank_span_range_row,
      ← A.finrank_span_range_col, finrank_span_eq_card hli, Fintype.card_fin]
  let e' : Fin d ≃ β := (Fintype.equivFinOfCardEq hcard).symm
  let v (m : ℕ) (i : Fin d) := f (b i) m
  let n₀ (i : Fin d) : ℕ := k (e' i)
  have hnd : (sample v n₀).det ≠ 0 := by
    let Y := (Int.castRingHom ℚ).mapMatrix (sample v n₀)
    have hY : LinearIndependent ℚ Y.row := hki.comp e' e'.injective
    have hinv : IsUnit Y.det :=
      (Matrix.isUnit_iff_isUnit_det Y).mp (Matrix.linearIndependent_row_iff_isUnit.mp hY)
    intro hz
    apply hinv.ne_zero
    rw [show Y.det = _ from ((Int.castRingHom ℚ).map_det (sample v n₀)).symm,
      hz, map_zero]
  have ex : ∃ s : ℕ, ∃ n : Fin d → ℕ,
      (∀ i, n i < M) ∧ (sample v n).det ≠ 0 ∧ (∑ i, n i) = s :=
    ⟨_, n₀, fun i => (k (e' i)).isLt, hnd, rfl⟩
  obtain ⟨n,hn,hne,heq⟩ := Nat.find_spec ex
  refine ⟨d,b,n,hn,hs,hne,?_⟩
  intro m hm hlt
  by_contra h
  exact Nat.find_min ex (heq ▸ hlt) ⟨m,fun i => lt_of_le_of_lt (hm i) (hn i),h,rfl⟩

/-- A sampled row must occur whenever a linear combination has its first
nonzero value there. -/
lemma first_in_sample {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hn : ∀ i, n i < M) (hne : (sample v n).det ≠ 0) (hmin : Minimal v n)
    (x : Fin M → ℚ)
    (hx : x ∈ Submodule.span ℚ (Set.range (fun j : Fin d => fun i : Fin M => (v i j : ℚ))))
    (l : Fin M) (hz : ∀ j : Fin M, j < l → x j = 0) (hxne : x l ≠ 0) :
    ∃ i, n i = l.val := by
  classical
  let A := sample v n
  let W (i : Fin d) := (A.updateRow i (v l.val)).det
  let s (i : Fin d) : Fin M := ⟨n i,hn i⟩
  have hcr : (A.det : ℚ) * x l = ∑ i, (W i : ℚ) * x (s i) := by
    clear hz hxne
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      have h := congrFun (Matrix.mulVec_cramer Aᵀ (v l.val)) j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
        Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h
      change (A.det : ℚ) * (v l.val j : ℚ) = ∑ i, (W i : ℚ) * (A i j : ℚ)
      simp only [W]
      rw [show (A.det : ℚ) * (v l.val j : ℚ) = ((A.det * v l.val j : ℤ) : ℚ) by simp]
      rw [← h, Int.cast_sum]
      exact sum_congr rfl (fun i _ => by rw [Int.cast_mul, mul_comm])
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply, mul_add, sum_add_distrib, ha, hb]
    | smul c a _ ha =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ha, mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
  by_contra! hnone
  have hzero (i : Fin d) : (W i : ℚ) * x (s i) = 0 := by
    rcases lt_or_gt_of_ne (hnone i) with h | h
    · rw [hz (s i) (show n i < l.val from h),mul_zero]
    · let m := Function.update n i l.val
      have hm : ∀ j, m j ≤ n j := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa [m] using h.le
        · simp [m,hj]
      have hlt : (∑ j, m j) < ∑ j, n j :=
        Finset.sum_lt_sum (fun j _ => hm j) ⟨i,mem_univ _,by simpa [m] using h⟩
      have he : A.updateRow i (v l.val) = sample v m := by
        ext j k
        by_cases hj : j = i
        · subst j
          simp [sample,m]
        · simp [A,sample,m,hj]
      have hwi : W i = 0 := by
        unfold W
        rw [he, hmin m hm hlt]
      rw [hwi,Int.cast_zero,zero_mul]
  have hnz : (A.det : ℚ) ≠ 0 := by exact_mod_cast hne
  exact mul_ne_zero hnz hxne (hcr.trans (Finset.sum_eq_zero fun i _ => hzero i))

end RankDet

open RankDet

/-- In an integer family satisfying prime-period congruences outside the
initial cut R, all rational linear relations are detected by K R rows.
The constant K is independent of the number of columns. -/
theorem early_rank (t C : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {R : ℕ}, 1 ≤ R →
      ∀ f : ι → ℕ → ℤ,
      (∀ i (p : ℕ), p.Prime → R < p → ∀ n, (p : ℤ) ∣ f i (n+p) - f i n) →
      (∀ i n, |(f i n : ℝ)| ≤ Real.exp (C * R + t * n)) →
      ∀ c : ι → ℚ, (∀ n < K * R, ∑ i, (f i n : ℚ) * c i = 0) →
      ∀ n, ∑ i, (f i n : ℚ) * c i = 0 := by
  classical
  obtain ⟨K,hK⟩ := rank_numeric t (C+t) ht ht1
  refine ⟨K+2,?_⟩
  intro ι _ R hR f hperiod hg c hz
  by_contra! hex
  let m := Nat.find hex
  have hm : ∑ i, (f i m : ℚ) * c i ≠ 0 := Nat.find_spec hex
  have hbefore (r : ℕ) (hr : r < m) : ∑ i, (f i r : ℚ) * c i = 0 :=
    not_ne_iff.mp (Nat.find_min hex hr)
  have hbig : (K+2)*R ≤ m := le_of_not_gt (fun h => hm (hz m h))
  rw [Nat.add_mul] at hbig
  let g : (ι × Fin R) → ℕ → ℤ := fun a n => f a.1 (n + a.2.val)
  obtain ⟨d,b,n,hn,hs,hne,hmin⟩ := choose_minor g (m+1)
  let v (r : ℕ) (i : Fin d) := g (b i) r
  have hper (p : ℕ) (hp : p.Prime) (hRp : R < p) (r : ℕ) (i : Fin d) :
      (p : ℤ) ∣ v (r+p) i - v r i := by
    simp only [v,g]
    rw [Nat.add_right_comm r p]
    exact hperiod _ p hp hRp _
  have hu (i j : Fin d) :
      |(v (n i) j : ℝ)| ≤ Real.exp ((C+t)*R+t*(n i)) := by
    refine (hg _ _).trans (Real.exp_le_exp.mpr ?_)
    have hbr : ((b j).2.val : ℝ) ≤ R := Nat.cast_le.mpr (b j).2.isLt.le
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hbr ht.le]
  have hsum := hK hR n (injective_indices hne) (det_estimate hmin hne hper _ hu)
  have hhit (k : Fin R) : ∃ i, n i = m - k.val := by
    let l : Fin (m+1) := ⟨m-k.val,by omega⟩
    let x : Fin (m+1) → ℚ := ∑ i, c i • trunc g (m+1) (i,k)
    have hx : x ∈ Submodule.span ℚ (Set.range (trunc g (m+1) ∘ b)) := by
      rw [hs]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,k),rfl⟩))
    have he (j : Fin (m+1)) : x j = ∑ i, (f i (j.val+k.val) : ℚ) * c i := by
      simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, trunc, g]
      exact sum_congr rfl (fun i _ => mul_comm _ _)
    refine first_in_sample hn hne hmin x hx l ?_ ?_
    · intro j hj
      rw [he]
      apply hbefore
      change j.val < m-k.val at hj
      omega
    · rw [he]
      change (∑ i, (f i (m-k.val + k.val) : ℚ) * c i) ≠ 0
      rwa [Nat.sub_add_cancel (show k.val ≤ m by omega)]
  choose a ha using hhit
  have hinj : Function.Injective a := by
    intro i j hij
    have h := congrArg n hij
    rw [ha i,ha j] at h
    exact Fin.ext (by omega)
  have hlow : R * (m-R) ≤ ∑ i, n i := by
    calc
      _ = ∑ _k : Fin R, (m-R) := by simp
      _ ≤ ∑ k, n (a k) := by
        refine sum_le_sum ?_
        intro k _
        rw [ha]
        omega
      _ = ∑ i ∈ univ.image a, n i := (sum_image hinj.injOn).symm
      _ ≤ ∑ i, n i := sum_le_sum_of_subset (subset_univ _)
  have hlt : K*R*R < R*(m-R) := by
    rw [Nat.mul_comm R (m-R)]
    exact Nat.mul_lt_mul_of_pos_right (show K*R < m-R by omega) hR
  exact (not_lt_of_ge (hlow.trans hsum)) hlt

end Ruzsa

