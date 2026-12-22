module

public import Ruzsa.System

@[expose] public section

/-!
# Existence of a scalar differential equation for a controlled series

The finite coefficient test in Controlled gives a relation between sufficiently
many translated columns. We use the minimum order of dependence to obtain an
independent initial row and a nonzero leading polynomial.
-/

noncomputable section
namespace Ruzsa
open Polynomial Finset

/-- Collect a finite family of integer coefficients as a polynomial. -/
private def assemble {R : ℕ} (c : Fin (R + 1) → ℤ) : ℤ[X] :=
  ∑ j, Polynomial.C (c j) * X ^ j.val

private theorem assemble_coeff {R : ℕ} (c : Fin (R + 1) → ℤ) (j : Fin (R + 1)) :
    (assemble c).coeff j.val = c j := by
  simp only [assemble, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right (fun he => hij (Fin.ext he.symm))
  · simp

private theorem assemble_mul {R : ℕ} (c : Fin (R + 1) → ℤ) (u : PowerSeries ℤ) :
    (assemble c : PowerSeries ℤ) * u =
        ∑ j, (c j : PowerSeries ℤ) * (PowerSeries.X ^ j.val * u) := by
  have hcast (z : ℤ) : PowerSeries.C z = (z : PowerSeries ℤ) := by
    simpa only [Int.cast_id] using (map_intCast (PowerSeries.C (R := ℤ)) z)
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [assemble, map_sum, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, hcast, Finset.sum_mul, mul_assoc]

/-- Only the rank part of Controlled is needed. -/
theorem exists_dependent_prefix (g : PowerSeries ℤ) (hc : Controlled g)
    (hshort : ∀ i : ℕ, ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g)) :
    ∃ k : ℕ, ¬RowIndep (fun i : Fin (k+1) => theta^[i.val] g) := by
  classical
  obtain ⟨K, hK⟩ := hc.1
  choose r hr using hshort
  let R := (∑ i : Fin (K+1), r i.val) + 1
  have hR : 1 ≤ R := Nat.succ_pos _
  let I := Fin (K + 1) × Fin (R + 1)
  let f : I → PowerSeries ℤ := fun i => theta^[i.1.val] g
  let l : I → ℕ := fun i => i.2.val
  have hf (i : I) : ShortJet g R (f i) := by
    apply hr i.1.val R
    exact le_trans (Finset.single_le_sum (f := fun j : Fin (K+1) => r j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.1)) (Nat.le_succ _)
  have hl (i : I) : l i ≤ R := Nat.le_of_lt_succ i.2.isLt
  let v : I → Fin (K*R) → ℤ := fun i n =>
    PowerSeries.coeff n.val (PowerSeries.X ^ l i * f i)
  have hdep : ¬LinearIndependent ℤ v := by
    intro h
    have hcard := h.fintype_card_le_finrank
    simp only [I, Fintype.card_prod, Fintype.card_fin, Module.finrank_pi] at hcard
    nlinarith
  obtain ⟨c, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hzero := hK hR f hf l hl c (by
    intro n hn
    have ht := congrFun hsum (⟨n, hn⟩ : Fin (K * R))
    simpa only [v, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using ht)
  refine ⟨K, ?_⟩
  intro hind
  have hz : (∑ j : Fin (K + 1),
      (assemble (fun k : Fin (R+1) => c (j,k)) : PowerSeries ℤ) * theta^[j.val] g) = 0 := by
    simp_rw [assemble_mul]
    rw [Fintype.sum_prod_type] at hzero
    exact hzero
  have hj := hind (fun j => assemble (fun k : Fin (R+1) => c (j,k))) hz i.1
  have hj' := congrArg (fun p : ℤ[X] => p.coeff i.2.val) hj
  apply hi
  simpa only [assemble_coeff, Polynomial.coeff_zero] using hj'

theorem exists_equation (g : PowerSeries ℤ) (hg : g ≠ 0) (hc : Controlled g)
    (hshort : ∀ i : ℕ, ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g)) :
    ∃ r : ℕ, 0 < r ∧ RowIndep (fun i : Fin r => theta^[i.val] g) ∧
    ∃ (Q : ℤ[X]) (w : Fin r → ℤ[X]), Q ≠ 0 ∧
        (Q : PowerSeries ℤ) * theta^[r] g =
          ∑ i, (w i : PowerSeries ℤ) * theta^[i.val] g := by
  classical
  have hex := exists_dependent_prefix g hc hshort
  let r := Nat.find hex
  have hbad : ¬RowIndep (fun i : Fin (r+1) => theta^[i.val] g) := Nat.find_spec hex
  have hr : 0 < r := by
    by_contra! h
    have h0 : r = 0 := Nat.eq_zero_of_le_zero h
    rw [h0] at hbad
    apply hbad
    intro P heq i
    have hz : (P 0 : PowerSeries ℤ) * g = 0 := by simpa using heq
    have hpoly : P 0 = 0 :=
      Polynomial.coe_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hg)
    simpa only [Fin.eq_zero i] using hpoly
  have hprev : RowIndep (fun i : Fin r => theta^[i.val] g) := by
    have hmin : ¬¬RowIndep (fun i : Fin (r-1+1) => theta^[i.val] g) :=
      Nat.find_min hex (Nat.sub_lt hr Nat.one_pos)
    rw [Nat.sub_add_cancel hr] at hmin
    exact not_not.mp hmin
  unfold RowIndep at hbad
  push Not at hbad
  obtain ⟨P, hsum, i, hi⟩ := hbad
  rw [Fin.sum_univ_castSucc] at hsum
  have hlead : P (Fin.last r) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.coe_zero, zero_mul, add_zero] at hsum
    have hP := hprev (fun j => P j.castSucc) hsum
    exact hi (Fin.lastCases (motive := fun j => P j = 0) hz hP i)
  refine ⟨r, hr, hprev, -P (Fin.last r), (fun j => P j.castSucc), neg_ne_zero.mpr hlead, ?_⟩
  rw [Polynomial.coe_neg, neg_mul]
  exact (eq_neg_of_add_eq_zero_left hsum).symm


/-- Put a minimal scalar equation in integral companion form. -/
theorem system_of_controlled (g : PowerSeries ℤ) (hg : g ≠ 0) (hc : Controlled g)
    (hshort : ∀ i : ℕ, ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g)) :
    ∃ r : ℕ, ∃ S : EulerData r, S.g = g := by
  obtain ⟨r, hr, hind, Q, w, hQ, heq⟩ := exists_equation g hg hc hshort
  let Y : Fin r → PowerSeries ℤ := fun i => theta^[i.val] g
  let C : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of fun i j =>
    if i.val + 1 < r then (if i.val + 1 = j.val then Q else 0) else w j
  have hupper (i j : Fin r) (h : i.val + 1 < r) :
      C i j = if i.val + 1 = j.val then Q else 0 := by
    simp [C, h]
  have hsys (i : Fin r) :
      (Q : PowerSeries ℤ) * theta (Y i) = ∑ j, (C i j : PowerSeries ℤ) * Y j := by
    by_cases h : i.val + 1 < r
    · let j : Fin r := ⟨i.val + 1, h⟩
      rw [sum_eq_single j]
      · rw [hupper i j h, ite_eq_left rfl]
        simp only [Y, j, Function.iterate_succ_apply']
      · intro j' _ hj'
        have hne : i.val + 1 ≠ j'.val := fun e => hj' (Fin.ext e.symm)
        rw [hupper i j' h, ite_eq_right hne, Polynomial.coe_zero, zero_mul]
      · simp
    · have he : i.val + 1 = r := by omega
      have ht : theta (Y i) = theta^[r] g :=
        (Function.iterate_succ_apply' theta i.val g).symm.trans
          (congrArg (fun m => theta^[m] g) he)
      rw [ht, heq]
      apply Finset.sum_congr rfl
      intro j _
      have hij : C i j = w j := by simp [C, h]
      rw [hij]
  let S : EulerData r := {
    hr := hr
    Y := Y
    Q := Q
    C := C
    hQ := hQ
    indep := hind
    upper := hupper
    sys := hsys
    cyclic := fun _ => rfl
  }
  exact ⟨r, S, rfl⟩

end Ruzsa

