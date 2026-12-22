module

public import Ruzsa.Control
public import Ruzsa.Binomial
public import Ruzsa.Rank
public import Ruzsa.Newton
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

/-!
# The columns of the Newton series

After dropping the first R rows, a column is the Newton transform of
a shifted forward difference of a binomially weighted sequence.
-/

namespace Ruzsa

open Finset

/-- The coefficient in row n of the column with shift i and order j. -/
def colEntry (a : ℕ → ℤ) (i j n : ℕ) : ℤ :=
  if i ≤ n then ((n - i).choose j : ℤ) * newton a (n - i) else 0

theorem column_coeff (a : ℕ → ℤ) (i j n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ i * bop j (PowerSeries.mk (newton a))) =
      colEntry a i j n := by
  simp only [PowerSeries.coeff_X_pow_mul', coeff_bop, PowerSeries.coeff_mk, colEntry]

private def colWeight (a : ℕ → ℤ) (j n : ℕ) : ℤ :=
  (n.choose j : ℤ) * ((fwdDiff (1 : ℕ))^[j] a) (n - j)

private theorem col_newton_iter (a : ℕ → ℤ) (s n : ℕ) :
    newton ((fwdDiff (1 : ℕ))^[s] a) n = newton a (s+n) := by
  rw [Nat.add_comm s n]
  simp only [newton, Function.iterate_add_apply]

private theorem colWeight_sum (a : ℕ → ℤ) (j n : ℕ) :
    colWeight a j n =
      ∑ k ∈ range (n+1), (n.choose k : ℤ) * ((k.choose j : ℤ) * newton a k) := by
  by_cases h : j ≤ n
  · let b := (fwdDiff (1 : ℕ))^[j] a
    have hpre : (∑ k ∈ range j, (n.choose k : ℤ) * ((k.choose j : ℤ) * newton a k)) = 0 := by
      exact sum_eq_zero fun k hk => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
    rw [show n+1 = j+(n-j+1) by omega, sum_range_add, hpre, zero_add]
    change (n.choose j : ℤ) * b (n-j) = _
    rw [← newton_inversion b (n-j), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc : (n.choose (j+k) : ℤ) * ((j+k).choose j : ℤ) =
        (n.choose j : ℤ) * ((n-j).choose k : ℤ) := by
      exact_mod_cast (show n.choose (j+k) * (j+k).choose j = n.choose j * (n-j).choose k by
        rw [Nat.choose_mul (Nat.le_add_right j k), Nat.add_sub_cancel_left])
    rw [← mul_assoc, ← mul_assoc, hc, col_newton_iter]
  · have hn : n < j := by omega
    rw [colWeight, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, zero_mul]
    symm
    refine sum_eq_zero fun k hk => ?_
    have hkj : k < j := by have := mem_range.mp hk; omega
    simp [Nat.choose_eq_zero_of_lt hkj]

private theorem newton_colWeight (a : ℕ → ℤ) (j n : ℕ) :
    newton (colWeight a j) n = (n.choose j : ℤ) * newton a n := by
  rw [show colWeight a j =
      (fun m => ∑ k ∈ range (m+1), (m.choose k : ℤ) * ((k.choose j : ℤ) * newton a k))
        from funext (colWeight_sum a j)]
  exact newton_of_binom_sum (fun k => (k.choose j : ℤ) * newton a k) n

private def colSource (a : ℕ → ℤ) (R i j : ℕ) : ℕ → ℤ :=
  (fwdDiff (1 : ℕ))^[R-i] (colWeight a j)

private theorem newton_colSource (a : ℕ → ℤ) {R i : ℕ} (hi : i ≤ R) (j n : ℕ) :
    newton (colSource a R i j) n = colEntry a i j (R + n) := by
  rw [colSource, col_newton_iter, newton_colWeight, colEntry, ite_eq_left (by omega),
    show R+n-i=R-i+n by omega]

private theorem col_diff_mod {p : ℕ} {a : ℕ → ℤ}
    (h : ∀ n : ℕ, a n ≡ a (n+p) [ZMOD (p : ℤ)]) (s n : ℕ) :
    ((fwdDiff (1 : ℕ))^[s] a) n ≡ ((fwdDiff (1 : ℕ))^[s] a) (n+p) [ZMOD (p : ℤ)] := by
  induction s generalizing n with
  | zero => exact h n
  | succ s ih =>
    simp only [Function.iterate_succ_apply', fwdDiff]
    rw [show n+p+1=n+1+p by omega]
    exact (ih (n+1)).sub (ih n)

private theorem col_choose_mod {p j : ℕ} (hp : p.Prime) (hj : j < p) (n : ℕ) :
    (n.choose j : ℤ) ≡ ((n+p).choose j : ℤ) [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h (k : ℕ) : (k.choose j : ℤ) ≡ ((k%p).choose j : ℤ) [ZMOD (p : ℤ)] := by
    simpa only [Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.choose_zero_right, Nat.cast_one,
      mul_one] using (Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := k) (k := j))
  exact (h n).trans (by simpa only [Nat.add_mod_right] using (h (n+p)).symm)

private theorem colSource_primary (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    {R i j p : ℕ} (hj : j ≤ R) (hp : p.Prime) (hRp : R < p) (n : ℕ) :
    (p : ℤ) ∣ colSource a R i j (n+p) - colSource a R i j n := by
  rw [← Int.modEq_iff_dvd]
  apply col_diff_mod (s := R-i) (a := colWeight a j)
  intro m
  have hc := col_choose_mod hp (hj.trans_lt hRp) m
  unfold colWeight
  by_cases h : j ≤ m
  · rw [show m+p-j=m-j+p by omega]
    exact hc.mul (col_diff_mod (fun n => Int.modEq_iff_dvd.mpr (ha p hp n)) j (m-j))
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero, zero_mul]
    rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero] at hc
    exact (by simpa only [zero_mul] using hc.mul (Int.ModEq.refl
      (((fwdDiff (1 : ℕ))^[j] a) (m+p-j))))

private theorem col_diff_bound {a : ℕ → ℤ} {B t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t * n)) (s n : ℕ) :
    |(((fwdDiff (1 : ℕ))^[s] a) n : ℝ)| ≤
      Real.exp (B + (1+t)*s + t*n) := by
  induction s generalizing n with
  | zero => simpa using hg n
  | succ s ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, Int.cast_sub]
    refine (abs_sub ..).trans ((add_le_add (ih (n+1)) (ih n)).trans ?_)
    have hstep : Real.exp (B + (1 + t) * s + t * n) ≤
        Real.exp (B + (1 + t) * s + t * ((n+1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    refine (add_le_add le_rfl hstep).trans ?_
    rw [← two_mul]
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    exact le_of_eq (by ring)

private theorem col_choose_bound (n j : ℕ) {d : ℝ} (hd : 0 < d) :
    (n.choose j : ℝ) ≤ Real.exp (d*n + |Real.log d| * j) := by
  by_cases hj : j ≤ n
  · have hc : d^j * (n.choose j : ℝ) ≤ (d+1)^n := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      exact single_le_sum (f := fun i => d^i * (n.choose i : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
    have h : d^j * (n.choose j : ℝ) ≤ Real.exp d ^ n :=
      hc.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) n)
    rw [← Real.exp_natCast_mul] at h
    apply le_of_mul_le_mul_left _ (pow_pos hd j)
    refine h.trans ?_
    conv_rhs =>
      lhs
      rw [← Real.exp_log hd, ← Real.exp_natCast_mul]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (j : ℝ) by positivity)
      (show 0 ≤ Real.log d + |Real.log d| by linarith [neg_le_abs (Real.log d)])]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hj), Nat.cast_zero]
    exact (Real.exp_pos _).le

private theorem colWeight_bound (a : ℕ → ℤ) (B t w : ℝ) (ht : 0 < t) (htw : t < w)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) (j n : ℕ) :
    |(colWeight a j n : ℝ)| ≤ Real.exp (B + (1+t+|Real.log (w-t)|)*j + w*n) := by
  unfold colWeight
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul (col_choose_bound n j (sub_pos.mpr htw))
    (col_diff_bound ht.le hg j (n-j)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn : ((n-j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
  linarith [mul_le_mul_of_nonneg_left hn ht.le]

private theorem colSource_bound (a : ℕ → ℤ) (B t w : ℝ) (ht : 0 < t) (htw : t < w)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) {R i j : ℕ} (hR : 1 ≤ R)
    (hj : j ≤ R) (n : ℕ) :
    |(colSource a R i j n : ℝ)| ≤
      Real.exp ((|B| + (1+t+|Real.log (w-t)|) + (1+w))*R + w*n) := by
  have hw := ht.trans htw
  refine (col_diff_bound hw.le (colWeight_bound a B t w ht htw hg j) (R-i) n).trans ?_
  apply Real.exp_le_exp.mpr
  have hB : B ≤ |B| * R :=
    (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) (by exact_mod_cast hR))
  have h1 : (1+t+|Real.log (w-t)|)*(j : ℝ) ≤ (1+t+|Real.log (w-t)|)*(R : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
  have h2 : (1+w)*((R-i : ℕ) : ℝ) ≤ (1+w)*(R : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le R i) (by positivity)
  linarith

/-- A uniform height bound for the first KR entries of any column. -/
theorem column_growth (a : ℕ → ℤ) (B t : ℝ) (ht : 0 < t)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) (K : ℕ) :
    ∃ C : ℝ, ∀ R i j n : ℕ, 1 ≤ R → n < K * R →
      |(colEntry a i j n : ℝ)| ≤ Real.exp (C * R) := by
  refine ⟨|B| + (2+t) * K, ?_⟩
  intro R i j n hR hn
  unfold colEntry
  split
  · rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hc : ((n-i).choose j : ℝ) ≤ Real.exp ((n-i : ℕ) : ℝ) := by
      simpa using col_choose_bound (n-i) j (show (0 : ℝ) < 1 by norm_num)
    refine (mul_le_mul hc (col_diff_bound ht.le hg (n-i) 0)
      (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Nat.cast_zero]
    apply Real.exp_le_exp.mpr
    have hB : B ≤ |B| * R :=
      (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) (by exact_mod_cast hR))
    have hn' : ((n-i : ℕ) : ℝ) ≤ (K : ℝ)*R := by
      exact_mod_cast (Nat.sub_le n i).trans hn.le
    linarith [mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2+t by positivity)]
  · rw [Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

private theorem col_sum_transfer {ι : Type} [Fintype ι]
    (c : ι → ℚ) (a : ι → ℕ → ℤ) (b : ℕ → ℤ) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i, (a i m : ℚ) * c i = 0) :
    ∑ i, ((∑ m ∈ range (n+1), b m * a i m : ℤ) : ℚ) * c i = 0 := by
  simp only [Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  rw [← mul_sum, h m (Nat.le_of_lt_succ (mem_range.mp hm)), mul_zero]

private theorem col_sum_inverse {ι : Type} [Fintype ι]
    (c : ι → ℚ) (a : ι → ℕ → ℤ) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i, (newton (a i) m : ℚ) * c i = 0) :
    ∑ i, (a i n : ℚ) * c i = 0 := by
  have hs := col_sum_transfer c (fun i => newton (a i)) (fun m => (n.choose m : ℤ)) n h
  simpa only [newton_inversion] using hs

private theorem col_sum_forward {ι : Type} [Fintype ι]
    (c : ι → ℚ) (a : ι → ℕ → ℤ) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i, (a i m : ℚ) * c i = 0) :
    ∑ i, (newton (a i) n : ℚ) * c i = 0 := by
  simp only [newton_eq_sum]
  exact col_sum_transfer c a (fun m => (-1 : ℤ) ^ (n-m) * (n.choose m : ℤ)) n h

/-- Linear dependence of finitely many columns is detected in a prefix
whose length grows linearly in the largest shift or order. -/
theorem column_rank (a : ℕ → ℤ) (B t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) :
    ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {R : ℕ}, 1 ≤ R → ∀ i j : ι → ℕ,
      (∀ k, i k ≤ R) → (∀ k, j k ≤ R) → ∀ c : ι → ℚ,
      (∀ n < K * R, ∑ k, (colEntry a (i k) (j k) n : ℚ) * c k = 0) →
      ∀ n, ∑ k, (colEntry a (i k) (j k) n : ℚ) * c k = 0 := by
  let w := (t+1)/2
  have htw : t < w := by unfold w; linarith
  have hw : w < 1 := by unfold w; linarith
  let C := |B| + (1+t+|Real.log (w-t)|) + (1+w)
  obtain ⟨K, hK⟩ := early_rank w C (ht.trans htw) hw
  refine ⟨K+1, ?_⟩
  intro ι hι R hR i j hi hj c hpre
  let f : ι → ℕ → ℤ := fun k => colSource a R (i k) (j k)
  have hrow (k : ι) (m : ℕ) :
      newton (f k) m = colEntry a (i k) (j k) (R+m) :=
    newton_colSource a (hi k) (j k) m
  have hsrc : ∀ n, ∑ k, (f k n : ℚ) * c k = 0 := by
    apply hK hR f (fun k p hp hRp n => colSource_primary a ha (hj k) hp hRp n)
      (fun k n => colSource_bound a B t w ht htw hg hR (hj k) n) c
    intro n hn
    apply col_sum_inverse
    intro m hm
    simp only [hrow]
    exact hpre (R+m) (by rw [Nat.add_mul, one_mul]; omega)
  intro n
  by_cases hn : R ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [← hrow]
    exact col_sum_forward c f m (fun l _ => hsrc l)
  · exact hpre n (by rw [Nat.add_mul, one_mul]; omega)


/-- Any fixed iterate of Euler differentiation is a short jet once the
allowed order and coefficients are large enough. -/
theorem theta_short (g : PowerSeries ℤ) (i : ℕ) :
    ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g) := by
  obtain ⟨b, hb⟩ := exists_newton_int ((Polynomial.X : Polynomial ℚ)^i) i (by simp)
    (fun n => ⟨(n : ℤ)^i, by simp⟩)
  let c : Fin (i+1) → ℤ := fun j => b j.val
  have hb' (n : ℕ) : (n : ℤ)^i = ∑ j : Fin (i+1), c j * (n.choose j.val : ℤ) := by
    have h := congrArg (Polynomial.eval (n : ℚ)) hb
    rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at h
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      binomPoly_eval_nat] at h
    exact_mod_cast h
  have hθ (d n : ℕ) : PowerSeries.coeff n (theta^[d] g) = (n : ℤ)^d * PowerSeries.coeff n g := by
    induction d with
    | zero => simp
    | succ d ih => rw [Function.iterate_succ_apply', coeff_theta, ih, pow_succ', mul_assoc]
  refine ⟨max i (∑ j, (c j).natAbs), ?_⟩
  intro L hL
  refine ⟨i, (le_max_left ..).trans hL, c, ?_, ?_⟩
  · intro j
    refine le_trans ?_ ((le_max_right ..).trans hL)
    exact single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  · ext n
    rw [hθ, hb', sum_mul, map_sum]
    apply sum_congr rfl
    intro j _
    rw [PowerSeries.coeff_intCast_mul, coeff_bop, Int.cast_id, mul_assoc]

/-- Expand a shifted short jet without changing the coefficient ring. -/
private theorem col_short_coeff (a : ℕ → ℤ) (l n d : ℕ) (b : Fin (d+1) → ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ l *
      (∑ j, (b j : PowerSeries ℤ) * bop j.val (PowerSeries.mk (newton a)))) =
      ∑ j, b j * colEntry a l j.val n := by
  rw [mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm, PowerSeries.coeff_intCast_mul, column_coeff, Int.cast_id]


/-- Control of all shifted short jets follows from the column estimate and
the reduction to the inverse Newton transform. -/
theorem controlled_of_primary (a : ℕ → ℤ) (B t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) :
    Controlled (PowerSeries.mk (newton a)) := by
  classical
  constructor
  · obtain ⟨K,hK⟩ := column_rank a B t ht ht1 ha hg
    refine ⟨K, ?_⟩
    intro ι hι R hR f hf l hl c hz
    unfold ShortJet at hf
    choose d hd hdb using hf
    choose b hb hfb using hdb
    have hexp (n : ℕ) :
        (∑ i, c i * PowerSeries.coeff n (PowerSeries.X ^ l i * f i)) =
          ∑ k : (i : ι) × Fin (d i + 1),
            colEntry a (l k.1) k.2.val n * (c k.1 * b k.1 k.2) := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [hfb i, col_short_coeff, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hrank := hK (ι := (i : ι) × Fin (d i + 1)) hR
      (fun k => l k.1) (fun k => k.2.val) (fun k => hl k.1)
      (fun k => (Nat.le_of_lt_succ k.2.isLt).trans (hd k.1))
      (fun k => ((c k.1 * b k.1 k.2 : ℤ) : ℚ)) (by
        intro n hn
        have h := (hexp n).symm.trans (hz n hn)
        exact_mod_cast h)
    ext n
    simp only [map_sum, map_zero, PowerSeries.coeff_intCast_mul, Int.cast_id]
    rw [hexp]
    exact_mod_cast hrank n
  · intro K
    obtain ⟨C,hC⟩ := column_growth a B t ht hg K
    obtain ⟨M,hM⟩ := exists_nat_gt (C + 2)
    refine ⟨M, ?_⟩
    intro R hR u hu l _ n hn
    obtain ⟨d,hd,b,hb,rfl⟩ := hu
    rw [col_short_coeff, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (d+1), (R : ℝ) * Real.exp (C * R) := by
        refine sum_le_sum fun j _ => ?_
        rw [Int.cast_mul, abs_mul]
        have hbj : |(b j : ℝ)| ≤ R := by
          have h : ((b j).natAbs : ℝ) ≤ R := by exact_mod_cast hb j
          simpa only [Nat.cast_natAbs, Int.cast_abs] using h
        exact mul_le_mul hbj (hC R l j.val n hR hn) (abs_nonneg _) (by positivity)
      _ = ((d+1 : ℕ) : ℝ) * ((R : ℝ) * Real.exp (C * R)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Real.exp R * (Real.exp R * Real.exp (C * R)) := by
        have h1 : ((d+1 : ℕ) : ℝ) ≤ Real.exp R := by
          push_cast
          exact (add_le_add_left (by exact_mod_cast hd) 1).trans (Real.add_one_le_exp _)
        have h2 : (R : ℝ) ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp ((M : ℝ) * R) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (α := ℝ) R)]

end Ruzsa

