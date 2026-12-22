module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The degree criterion at infinity for a fixed companion equation

A positive slope gives a nonzero row of leading coefficients whose growth is
at most exponential.  The denominator bound for the divided Euler derivatives
would then bound a factorial by an exponential.  All weights and polynomial
coefficients in the proof are integral.
-/

namespace Ruzsa

open Polynomial

namespace Regular

/-- The coefficient at a specified weight, or zero if no monomial reaches it. -/
private def edge (q u w : ℕ) (f : ℤ[X]) : ℤ :=
  if q * f.natDegree + u = w then f.leadingCoeff else 0

private def bound (q u w : ℕ) (f : ℤ[X]) : Prop :=
  f ≠ 0 → q * f.natDegree + u ≤ w

variable {q u w s t : ℕ} {f g : ℤ[X]}

@[simp] private lemma edge_zero (q u w : ℕ) : edge q u w 0 = 0 := by
  simp [edge]

@[simp] private lemma bound_zero (q u w : ℕ) : bound q u w 0 := by
  simp [bound]

private lemma edge_eq_coeff (hq : 0 < q) (hf : bound q u w f)
    {k : ℕ} (hk : q*k+u = w) : edge q u w f = f.coeff k := by
  by_cases hz : f = 0
  · simp [hz]
  have le := hf hz
  have lk : f.natDegree ≤ k := Nat.le_of_mul_le_mul_left (by omega) hq
  rcases lk.eq_or_lt with e | h
  · subst k
    simp [edge, hk]
  · have hlt := Nat.mul_lt_mul_of_pos_left h hq
    rw [coeff_eq_zero_of_natDegree_lt h]
    simp [edge, show q * f.natDegree + u ≠ w by omega]

private lemma bound_add (hf : bound q u w f) (hg : bound q u w g) :
    bound q u w (f+g) := by
  by_cases h : f = 0
  · simpa [h] using hg
  by_cases h' : g = 0
  · simpa [h'] using hf
  intro _
  have hm := Nat.mul_le_mul_left q (natDegree_add_le f g)
  rcases le_total f.natDegree g.natDegree with e | e
  · rw [max_eq_right e] at hm
    exact (Nat.add_le_add_right hm _).trans (hg h')
  · rw [max_eq_left e] at hm
    exact (Nat.add_le_add_right hm _).trans (hf h)

private lemma edge_add (hq : 0 < q) (hf : bound q u w f) (hg : bound q u w g) :
    edge q u w (f+g) = edge q u w f + edge q u w g := by
  by_cases h : ∃ k, q*k+u = w
  · obtain ⟨k, hk⟩ := h
    rw [edge_eq_coeff hq (bound_add hf hg) hk, edge_eq_coeff hq hf hk,
      edge_eq_coeff hq hg hk, coeff_add]
  · push Not at h
    simp [edge, h]

private lemma edge_mul (hf : bound q s w f) (hg : bound q u (t+s) g) :
    bound q u (w+t) (f*g) ∧
      edge q u (w+t) (f*g) = edge q s w f * edge q u (t+s) g := by
  by_cases h : f = 0
  · simp [h]
  by_cases h' : g = 0
  · simp [h']
  have a := hf h
  have b := hg h'
  constructor
  · intro _
    rw [natDegree_mul h h', Nat.mul_add]
    omega
  · unfold edge
    rw [natDegree_mul h h', Nat.mul_add, leadingCoeff_mul]
    split_ifs <;> omega

private lemma edge_sum {ι : Type*} (hq : 0 < q) (F : ι → ℤ[X])
    (hF : ∀ i, bound q u w (F i)) (S : Finset ι) :
    bound q u w (∑ i ∈ S, F i) ∧ edge q u w (∑ i ∈ S, F i) =
      ∑ i ∈ S, edge q u w (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨bound_add (hF i) ih.1, (edge_add hq (hF i) ih.1).trans (congrArg _ ih.2)⟩

private lemma deg_theta (f : ℤ[X]) : (X * derivative f).natDegree ≤ f.natDegree := by
  by_cases hz : f.natDegree = 0
  · simp [derivative_of_natDegree_zero hz]
  have h := (natDegree_mul_le (p := (X : ℤ[X])) (q := derivative f))
  rw [natDegree_X] at h
  have := natDegree_derivative_lt hz
  omega

private lemma deg_scalar (f Q : ℤ[X]) (n : ℕ) :
    (Q * (X * derivative f) - (n : ℤ[X]) * (Q + X * derivative Q) * f).natDegree ≤
      Q.natDegree + f.natDegree := by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  · exact Nat.add_le_add_left (deg_theta f) _
  · apply Nat.add_le_add_right
    apply natDegree_mul_le.trans
    rw [natDegree_natCast, zero_add]
    exact (natDegree_add_le _ _).trans (max_le le_rfl (deg_theta Q))

private lemma edge_scalar (f Q : ℤ[X]) (n : ℕ)
    (hf : bound q u w f) (ht : q * Q.natDegree < t) :
    let g := Q * (X * derivative f) - (n : ℤ[X]) * (Q + X * derivative Q) * f
    bound q u (w+t) g ∧ edge q u (w+t) g = 0 := by
  by_cases h : f = 0
  · simp [h]
  have hm := Nat.mul_le_mul_left q (deg_scalar f Q n)
  rw [Nat.mul_add] at hm
  have := hf h
  dsimp only
  constructor
  · intro _
    omega
  · unfold edge
    exact ite_eq_right (by omega)

/-- We can take the denominator of the slope to be exactly r!. -/
private lemma choose_weight {r : ℕ} (Q : ℤ[X]) (a : Fin r → ℤ[X])
    (hbad : ∃ i, Q.natDegree < (a i).natDegree) :
    ∃ q h : ℕ, 0 < q ∧ 0 < h ∧
      (∀ i, q * (a i).natDegree + h*i.val ≤ q * Q.natDegree + h*r) ∧
      ∃ i, a i ≠ 0 ∧ q * (a i).natDegree + h*i.val = q * Q.natDegree + h*r := by
  obtain ⟨b,hb⟩ := hbad
  let q := r.factorial
  have hq : 0 < q := Nat.factorial_pos _
  let weight (i : Fin r) := (q / (r - i.val)) * ((a i).natDegree - Q.natDegree)
  have wt (i : Fin r) : weight i * (r-i.val) =
      q * (a i).natDegree - q * Q.natDegree := by
    have hd : r-i.val ∣ q := Nat.dvd_factorial (by omega) (by omega)
    unfold weight
    rw [mul_right_comm, Nat.div_mul_cancel hd, Nat.mul_sub]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ weight
    ⟨b,Finset.mem_univ _⟩
  have hw : 0 < weight j := by
    have hwb := wt b
    have hlt := Nat.mul_lt_mul_of_pos_left hb hq
    have : 0 < weight b := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hwb
      omega
    exact this.trans_le (hj b (Finset.mem_univ _))
  refine ⟨q, weight j, hq, hw, ?_, j, ?_, ?_⟩
  · intro i
    have hl := Nat.mul_le_mul_right (r-i.val) (hj i (Finset.mem_univ _))
    rw [wt i, Nat.mul_sub] at hl
    have hle := Nat.mul_le_mul_left (weight j) i.isLt.le
    omega
  · intro hz
    have hpos := Nat.mul_pos hw (show 0 < r-j.val by omega)
    rw [wt, hz, natDegree_zero, Nat.mul_zero, Nat.zero_sub] at hpos
    omega
  · have hpos := Nat.mul_pos hw (show 0 < r-j.val by omega)
    have he := wt j
    rw [Nat.mul_sub] at he hpos
    omega

private lemma factorial_exceeds (B L : ℕ) :
    ∃ n, B^(n+1)*L^n < n.factorial := by
  let a := B*(L+1)
  let m := a^2
  let n := m+(m+1)
  refine ⟨n, ?_⟩
  calc
    B^(n+1) * L^n ≤ B^(n+1) * (L+1)^(n+1) := by
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left (Nat.le_succ L) n).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    _ = a^(n+1) := (mul_pow _ _ _).symm
    _ = m^(m+1) := by
      unfold m
      rw [← pow_mul, show n + 1 = 2 * (a^2 + 1) by dsimp [n,m]; omega]
    _ < (m+1)^(m+1) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
    _ ≤ m.factorial * (m+1)^(m+1) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n.factorial := Nat.factorial_mul_pow_le_factorial

private lemma factorial_lower {n : ℕ} {p Q V W : ℤ[X]} (hv : V ≠ 0) (hp : p ≠ 0)
    (he : V * p = (n.factorial : ℤ[X]) * Q^n * W) :
    n.factorial ≤ V.leadingCoeff.natAbs * p.leadingCoeff.natAbs := by
  apply Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hv))
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)))
  have hc := congrArg (fun f : ℤ[X] => f.leadingCoeff.natAbs) he
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul,
    ← C_eq_natCast, leadingCoeff_C, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_natCast] at hc
  rw [hc]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- The leading transition is a companion matrix with a nonzero last row.
It need not be invertible on the whole space. -/
private lemma companion_nonzero {r : ℕ} (last : Fin r) (hlast : last.val + 1 = r)
    (M : Fin r → Fin r → ℤ) (a : ℤ) (ha : a ≠ 0)
    (hs : ∀ i j : Fin r, i ≠ last → M i j = if i.val + 1 = j.val then a else 0)
    (hb : ∃ i, M last i ≠ 0)
    (v : ℕ → Fin r → ℤ)
    (h0 : ∀ i, v 0 i = if i.val = 0 then 1 else 0)
    (hv : ∀ n i, v (n+1) i = ∑ j, v n j * M j i) :
    ∀ n, ∃ i, v n i ≠ 0 := by
  let S := Finset.univ.filter fun i => M last i ≠ 0
  obtain ⟨b,hb⟩ := hb
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S Fin.val
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  have hnj : M last j ≠ 0 := (Finset.mem_filter.mp hj).2
  have above (n : ℕ) (i : Fin r) (hi : n < i.val) : v n i = 0 := by
    induction n generalizing i with
    | zero => simp [h0, show i.val ≠ 0 by omega]
    | succ n ih =>
      rw [hv]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = last
      · subst u
        rw [ih last (by omega), zero_mul]
      rw [hs u i hu]
      split
      · rw [ih u (by omega), zero_mul]
      · rw [mul_zero]
  have below (n : ℕ) (i : Fin r) (hi : i.val < n) (hij : i.val < j.val) :
      v n i = 0 := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      rw [hv]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = last
      · subst u
        have hmi : M last i = 0 := by
          by_contra hne
          exact hij.not_ge (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
        rw [hmi,mul_zero]
      rw [hs u i hu]
      split
      · rw [ih u (by omega) (by omega), zero_mul]
      · rw [mul_zero]
  intro n
  induction n with
  | zero =>
    refine ⟨⟨0,by omega⟩,?_⟩
    simp [h0]
  | succ n ih =>
    by_cases h : v n last ≠ 0
    · have hn : last.val ≤ n := le_of_not_gt (fun e => h (above n last e))
      refine ⟨j, ?_⟩
      rw [hv, Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
      · exact mul_ne_zero h hnj
      · intro u _ hu
        rw [hs u j hu]
        split
        · rw [below n u (by omega) (by omega), zero_mul]
        · rw [mul_zero]
    · obtain ⟨i,hi⟩ := ih
      have hil : i ≠ last := by rintro rfl; contradiction
      have hlt : i.val+1 < r := by omega
      let m : Fin r := ⟨i.val+1,hlt⟩
      refine ⟨m, ?_⟩
      rw [hv, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [hs i m hil, ite_eq_left rfl]
        exact mul_ne_zero hi ha
      · intro u _ hu
        by_cases hul : u = last
        · subst u
          rw [not_ne_iff.mp h,zero_mul]
        have hx : u.val+1 ≠ m.val := fun e => hu (Fin.ext (Nat.succ.inj e))
        rw [hs u m hul, ite_eq_right hx,mul_zero]

private lemma row_growth {r : ℕ} (M : Fin r → Fin r → ℤ)
    (v : ℕ → Fin r → ℤ)
    (h0 : ∀ i, v 0 i = if i.val = 0 then 1 else 0)
    (hv : ∀ n i, v (n+1) i = ∑ j, v n j * M j i) :
    ∃ L : ℕ, ∀ n i, (v n i).natAbs ≤ L^n := by
  let L := ∑ i, ∑ j, (M j i).natAbs
  refine ⟨L, ?_⟩
  intro n i
  induction n generalizing i with
  | zero => rw [h0]; split <;> simp
  | succ n ih =>
    rw [hv, pow_succ]
    have hcol : (∑ j, (M j i).natAbs) ≤ L :=
      Finset.single_le_sum (f := fun k => ∑ j, (M j k).natAbs)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    refine (Int.natAbs_sum_le _ _).trans
      (le_trans ?_ (Nat.mul_le_mul_left (L^n) hcol))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (ih j)

private lemma step_edge {r : ℕ} (Q : ℤ[X]) (C : Matrix (Fin r) (Fin r) ℤ[X])
    (P : ℕ → Fin r → ℤ[X])
    (hstep : ∀ n i, P (n+1) i =
      Q * (X * derivative (P n i)) - (n : ℤ[X]) * (Q + X * derivative Q) * P n i +
        ∑ j, P n j * C j i)
    (h : ℕ) (hq : 0 < q) (ht : q * Q.natDegree < t)
    (hC : ∀ j i, bound q (h*i.val) (t+h*j.val) (C j i))
    (n : ℕ) (hP : ∀ i, bound q (h*i.val) (n*t) (P n i)) (i : Fin r) :
    bound q (h*i.val) ((n+1)*t) (P (n+1) i) ∧
    edge q (h*i.val) ((n+1)*t) (P (n+1) i) =
      ∑ j, edge q (h*j.val) (n*t) (P n j) * edge q (h*i.val) (t+h*j.val) (C j i) := by
  have hmul (j : Fin r) := edge_mul (hP j) (hC j i)
  have hsum := edge_sum hq (fun j => P n j * C j i) (fun j => (hmul j).1) Finset.univ
  have hlow := edge_scalar (P n i) Q n (hP i) ht
  rw [hstep, Nat.succ_mul]
  refine ⟨bound_add hlow.1 hsum.1, ?_⟩
  rw [edge_add hq hlow.1 hsum.1, hlow.2, zero_add, hsum.2]
  exact Finset.sum_congr rfl fun j _ => (hmul j).2

end Regular

open Regular in
/-- A fixed Euler companion equation with exponentially bounded leading
denominators for the divided Euler derivatives is regular at infinity. -/
theorem regular_natDegree {r : ℕ} (hr : 0 < r)
    (Q : ℤ[X]) (hQ : Q ≠ 0)
    (C : Matrix (Fin r) (Fin r) ℤ[X])
    (hC : ∀ i j : Fin r, i.val + 1 < r → C i j = if i.val + 1 = j.val then Q else 0)
    (P : ℕ → Fin r → ℤ[X])
    (h0 : ∀ i, P 0 i = if i.val = 0 then 1 else 0)
    (hstep : ∀ n i, P (n+1) i = Q * (X * derivative (P n i)) -
      (n : ℤ[X]) * (Q + X * derivative Q) * P n i + ∑ j, P n j * C j i)
    (B : ℕ) (hh : ∀ n, ∃ (V : ℤ[X]) (W : Fin r → ℤ[X]),
      V ≠ 0 ∧ V.leadingCoeff.natAbs ≤ B^(n+1) ∧
      ∀ i, V * P n i = (n.factorial : ℤ[X]) * Q^n * W i) :
    ∀ i j, (C i j).natDegree ≤ Q.natDegree := by
  let last : Fin r := ⟨r-1, by omega⟩
  have hl : last.val+1 = r := by dsimp [last]; omega
  by_contra! hbad
  have hb : ∃ i, Q.natDegree < (C last i).natDegree := by
    obtain ⟨j,i,h⟩ := hbad
    by_cases hj : j = last
    · exact ⟨i, hj ▸ h⟩
    rw [hC j i (by omega)] at h
    split at h
    · omega
    · rw [natDegree_zero] at h
      omega
  obtain ⟨q,h,hq,hhpos,hmax,hatt⟩ := choose_weight Q (C last) hb
  let t := q * Q.natDegree + h
  have ht : q * Q.natDegree < t := by unfold t; omega
  have hl' : t + h*last.val = q*Q.natDegree + h*r := by
    have he := congrArg (h * ·) hl
    rw [Nat.mul_add,Nat.mul_one] at he
    unfold t
    omega
  let M (j i : Fin r) := edge q (h*i.val) (t+h*j.val) (C j i)
  have hm : ∃ i, M last i ≠ 0 := by
    obtain ⟨i,hi,e⟩ := hatt
    refine ⟨i, ?_⟩
    unfold M edge
    rw [hl', ite_eq_left e]
    exact leadingCoeff_ne_zero.mpr hi
  have shift (j i : Fin r) (hj : j ≠ last) :
      M j i = if j.val+1=i.val then Q.leadingCoeff else 0 := by
    unfold M
    rw [hC j i (by omega)]
    split
    · rename_i e
      unfold edge
      rw [← e, Nat.mul_add,Nat.mul_one]
      exact ite_eq_left (by unfold t; omega)
    · exact edge_zero _ _ _
  have hc (j i : Fin r) : bound q (h*i.val) (t+h*j.val) (C j i) := by
    by_cases hj : j = last
    · subst j
      rw [hl']
      exact fun _ => hmax i
    rw [hC j i (by omega)]
    split
    · rename_i e
      intro _
      rw [← e, Nat.mul_add, Nat.mul_one]
      unfold t
      omega
    · exact bound_zero _ _ _
  have hp (n : ℕ) (i : Fin r) : bound q (h*i.val) (n*t) (P n i) := by
    induction n generalizing i with
    | zero =>
      rw [h0]
      split
      · rename_i e
        simp [bound,e]
      · exact bound_zero _ _ _
    | succ n ih => exact (step_edge Q C P hstep h hq ht hc n ih i).1
  let v (n : ℕ) (i : Fin r) := edge q (h*i.val) (n*t) (P n i)
  have hv0 (i : Fin r) : v 0 i = if i.val = 0 then 1 else 0 := by
    unfold v
    rw [h0]
    split
    · rename_i e
      simp [edge,e]
    · exact edge_zero _ _ _
  have hv (n : ℕ) (i : Fin r) : v (n+1) i = ∑ j, v n j * M j i :=
    (step_edge Q C P hstep h hq ht hc n (hp n) i).2
  have hnz := companion_nonzero last hl M Q.leadingCoeff
    (leadingCoeff_ne_zero.mpr hQ) shift hm v hv0 hv
  obtain ⟨L,hL⟩ := row_growth M v hv0 hv
  obtain ⟨n,hn⟩ := factorial_exceeds B L
  obtain ⟨i,hi⟩ := hnz n
  obtain ⟨V,W,hV,he,hrep⟩ := hh n
  have hlead : v n i = (P n i).leadingCoeff := by
    unfold v edge at *
    split <;> simp_all
  have hpne : P n i ≠ 0 := leadingCoeff_ne_zero.mp (hlead ▸ hi)
  have low := factorial_lower hV hpne (hrep i)
  rw [← hlead] at low
  exact hn.not_ge (low.trans (Nat.mul_le_mul he (hL n i)))

end Ruzsa


