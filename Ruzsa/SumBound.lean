module

public import Ruzsa.Bounds
public import Ruzsa.Raw
public import Ruzsa.SmallRelation
public import Ruzsa.Initial

@[expose] public section

/-!
# Small denominators for every binary sum of divided Euler derivatives

The raw representation has degree linear in L. It is only used as a
witness in the small-relation lemma, so its factorial coefficients cause no
loss in the final bound.
-/

noncomputable section

namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

private theorem sumBound_jet {g : PowerSeries ℤ} {L R : ℕ} (hL : 1 ≤ L) (hR : L ≤ R)
    (b : Fin (L+1) → Bool) :
    ShortJet g R (∑ j, if b j then bop j.val g else 0) := by
  refine ⟨L, hR, fun j ↦ if b j then 1 else 0, ?_, ?_⟩
  · intro j
    cases hb : b j <;> simp [hb, hL.trans hR]
  · refine Finset.sum_congr rfl ?_
    intro j _
    cases hb : b j <;> simp [hb]

private theorem sumBound_raw (L : ℕ) (b : Fin (L+1) → Bool) :
    ((Polynomial.C (L.factorial : ℤ) * S.Q ^ L : ℤ[X]) : PowerSeries ℤ) *
      (∑ j, if b j then bop j.val S.g else 0) =
    ∑ i, ((∑ j, if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) * S.Y i := by
  have hcast (i : Fin r) :
      ((∑ j, if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) =
      ∑ j, if b j then (S.raw L j.val i : PowerSeries ℤ) else 0 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    cases hb : b j <;> simp
  simp only [hcast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  cases hb : b j
  · simp
  · simpa only [ite_true] using S.raw_rows L j.val (Nat.le_of_lt_succ j.isLt)

theorem sumBound_of_controlled (h : Controlled S.g) : S.SumBound := by
  classical
  obtain ⟨A, hA⟩ := S.uniform_short
  obtain ⟨B, hB⟩ := small_relation S.g h S.Y S.indep
  let M := 1 + A + S.Q.natDegree + ∑ i, ∑ j, (S.C i j).natDegree
  have hm : 1 ≤ M := by unfold M; omega
  have ham : A ≤ M := by unfold M; omega
  have hqm : S.Q.natDegree ≤ M := by unfold M; omega
  have hcm (i j) : (S.C i j).natDegree ≤ M := by
    have hi : (S.C i j).natDegree ≤ ∑ k, (S.C i k).natDegree :=
      Finset.single_le_sum (f := fun k ↦ (S.C i k).natDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    have hj : (∑ k, (S.C i k).natDegree) ≤ ∑ l, ∑ k, (S.C l k).natDegree :=
      Finset.single_le_sum (f := fun l ↦ ∑ k, (S.C l k).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact (hi.trans hj).trans (Nat.le_add_left _ _)
  refine ⟨B * M, ?_⟩
  intro L hL b
  have hLM : L ≤ L*M := Nat.le_mul_of_pos_right L hm
  have hAL : A ≤ L*M := ham.trans (Nat.le_mul_of_pos_left M hL)
  let H : ℤ[X] := Polynomial.C (L.factorial : ℤ) * S.Q ^ L
  let W : Fin r → ℤ[X] := fun i ↦ ∑ j, if b j then S.raw L j.val i else 0
  have hH : H ≠ 0 := by
    have hfact : (L.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hfact) (pow_ne_zero _ S.hQ)
  have hdeg : H.natDegree ≤ L*M := by
    unfold H
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_pow_le_of_le _ hqm
  have hW (i) : (W i).natDegree ≤ L*M := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    split
    · exact S.raw_deg M hqm hcm L j.val (Nat.le_of_lt_succ j.isLt) i
    · simp
  obtain ⟨V, P, hne, hb, hrel⟩ :=
    hB (L*M) (hL.trans hLM) (hA _ hAL) _ (sumBound_jet hL hLM b) H W hH hdeg hW
      (S.sumBound_raw L b)
  refine ⟨V, P, hne, ?_, hrel⟩
  rw [Nat.cast_mul] at hb ⊢
  convert hb using 2
  ring

end Ruzsa.EulerData




