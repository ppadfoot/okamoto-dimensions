import Okamoto.BitInfo

/-! # Information in a fair choice and the Hellinger distance (Section 3)

`φ x y = negMulLog((x+y)/2) - (negMulLog x + negMulLog y)/2` is the contribution of
one entry to the information in a fair choice between two laws. It lies between
a quarter of `(√x - √y)²` and `(√x - √y)²`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset

/-- Contribution of one entry to the information of a fair choice. -/
def phiF (x y : ℝ) : ℝ := negMulLog ((x + y) / 2) - (negMulLog x + negMulLog y) / 2

lemma xlog_term {x S : ℝ} (hx : 0 ≤ x) (hS : 0 < S) :
    x * log (2 * x / S) = x * log 2 - negMulLog x - x * log S := by
  rcases hx.lt_or_eq with h | h
  · rw [log_div (by positivity) hS.ne', log_mul two_ne_zero h.ne', negMulLog]; ring
  · rw [← h]; simp

lemma two_phiF {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hS : 0 < x + y) :
    2 * phiF x y = x * log (2 * x / (x + y)) + y * log (2 * y / (x + y)) := by
  rw [xlog_term hx hS, xlog_term hy hS, phiF, negMulLog, negMulLog,
    log_div hS.ne' two_ne_zero]
  ring

/-- Lower bound via `log w ≥ 1 - 1/w`. -/
lemma xlog_lower {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    2 * a ^ 2 - 2 * a * q ≤ a ^ 2 * log (a ^ 2 / q ^ 2) := by
  rcases ha.lt_or_eq with h | h
  · have hw : 0 < a / q := div_pos h hq
    have hl := log_le_sub_one_of_pos (inv_pos.mpr hw)
    rw [log_inv] at hl
    rw [show a ^ 2 / q ^ 2 = (a / q) ^ 2 by ring, log_pow]
    have : (a / q)⁻¹ = q / a := by rw [inv_div]
    rw [this] at hl
    have hqa : a ^ 2 * (q / a) = a * q := by field_simp
    push_cast
    nlinarith [sq_nonneg a]
  · rw [← h]; simp

theorem phiF_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (sqrt x - sqrt y) ^ 2 / 4 ≤ phiF x y := by
  rcases (add_nonneg hx hy).lt_or_eq with hS | hS
  · set a := sqrt x
    set b := sqrt y
    have ha : 0 ≤ a := sqrt_nonneg x
    have hb : 0 ≤ b := sqrt_nonneg y
    have hax : a ^ 2 = x := sq_sqrt hx
    have hby : b ^ 2 = y := sq_sqrt hy
    set q := sqrt ((x + y) / 2)
    have hq : 0 < q := sqrt_pos.mpr (by positivity)
    have hq2 : q ^ 2 = (x + y) / 2 := sq_sqrt (by positivity)
    have e1 : 2 * x / (x + y) = a ^ 2 / q ^ 2 := by rw [hq2, hax]; field_simp
    have e2 : 2 * y / (x + y) = b ^ 2 / q ^ 2 := by rw [hq2, hby]; field_simp
    have h2 := two_phiF hx hy hS
    rw [e1, e2, ← hax, ← hby] at h2
    have l1 := xlog_lower ha hq
    have l2 := xlog_lower hb hq
    rw [hax] at l1 h2; rw [hby] at l2 h2
    nlinarith [sq_nonneg (q - (a + b) / 2), hax, hby, hq2]
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, phiF]

theorem phiF_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : phiF x y ≤ (sqrt x - sqrt y) ^ 2 := by
  rcases (add_nonneg hx hy).lt_or_eq with hS | hS
  · have h2 := two_phiF hx hy hS
    have u1 : x * log (2 * x / (x + y)) ≤ x * (2 * x / (x + y) - 1) := by
      rcases hx.lt_or_eq with h | h
      · exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hx
      · rw [← h]; simp
    have u2 : y * log (2 * y / (x + y)) ≤ y * (2 * y / (x + y) - 1) := by
      rcases hy.lt_or_eq with h | h
      · exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hy
      · rw [← h]; simp
    have e : x * (2 * x / (x + y) - 1) + y * (2 * y / (x + y) - 1) = (x - y) ^ 2 / (x + y) := by
      field_simp; ring
    set a := sqrt x
    set b := sqrt y
    have hax : a ^ 2 = x := sq_sqrt hx
    have hby : b ^ 2 = y := sq_sqrt hy
    have ha : 0 ≤ a := sqrt_nonneg x
    have hb : 0 ≤ b := sqrt_nonneg y
    have key : (x - y) ^ 2 / (x + y) ≤ 2 * (a - b) ^ 2 := by
      rw [div_le_iff₀ hS, ← hax, ← hby]
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), mul_nonneg ha hb]
    linarith
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, phiF]

lemma phiF_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ phiF x y :=
  le_trans (by positivity) (phiF_lower hx hy)

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {U : Ω → ℝ}

lemma prodW_half_nonneg (hP : ∀ ω, 0 ≤ P ω) : ∀ q, 0 ≤ prodW P half q :=
  prodW_nonneg hP half_nonneg

lemma prodW_half_sum (h1 : ∑ ω, P ω = 1) : ∑ q, prodW P half q = 1 := by
  rw [sum_prodW, h1, half_sum, one_mul]

lemma mass_add_shift (P : Ω → ℝ) (L : Ω → ℤ) (j k : ℤ) :
    mass (prodW P half) (fun q => L q.1 + (if q.2 then j else 0)) k =
      (mass P L k + mass P L (k - j)) / 2 := by
  simp only [mass, sum_filter, Fintype.sum_prod_type, prodW, half, Fintype.sum_bool]
  rw [add_div, sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have e1 : (L ω + j = k) ↔ (L ω = k - j) := by omega
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, e1]
  split_ifs <;> ring

lemma mass_add_int (P : Ω → ℝ) (L : Ω → ℤ) (j k : ℤ) :
    mass P (fun ω => L ω + j) k = mass P L (k - j) := by
  simp only [mass]
  congr 1; ext ω; simp only [mem_filter, mem_univ, true_and]; omega

lemma mass_eq_zero_of_not_mem (P : Ω → ℝ) (L : Ω → ℤ) {k : ℤ} (hk : k ∉ univ.image L) :
    mass P L k = 0 := by
  rw [mass]; refine sum_eq_zero fun ω hω => absurd ?_ hk
  rw [← (mem_filter.mp hω).2]; exact mem_image_of_mem L (mem_univ ω)

/-- Information in a fair choice between a label and its translate by `j`. -/
theorem ent_shift_eq (L : Ω → ℤ) (j : ℤ) (S : Finset ℤ) (hS : univ.image L ⊆ S)
    (hSj : univ.image (fun ω => L ω + j) ⊆ S) :
    ent (prodW P half) (fun q => L q.1 + (if q.2 then j else 0)) - ent P L =
      ∑ k ∈ S, phiF (mass P L k) (mass P L (k - j)) := by
  have hmix : univ.image (fun q : Ω × Bool => L q.1 + (if q.2 then j else 0)) ⊆ S := by
    intro k hk
    obtain ⟨q, -, rfl⟩ := mem_image.mp hk
    by_cases h : q.2
    · simp only [h, ite_true]; exact hSj (mem_image_of_mem _ (mem_univ q.1))
    · simp only [h, Bool.false_eq_true, ite_false, add_zero]
      exact hS (mem_image_of_mem _ (mem_univ q.1))
  have e1 := ent_eq_sum_of_subset (P := prodW P half) S hmix
  have e2 := ent_eq_sum_of_subset (P := P) S hS
  have e3 := ent_eq_sum_of_subset (P := P) S hSj
  have e4 : ent P (fun ω => L ω + j) = ent P L :=
    ent_comp_injective (X := L) (f := fun x => x + j) (add_left_injective j)
  simp only [mass_add_shift, mass_add_int] at e1 e3
  have : ent P L = (ent P L + ent P (fun ω => L ω + j)) / 2 := by rw [e4]; ring
  rw [e1, this, e2, e3, ← sum_add_distrib, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [phiF]

/-- Squared Hellinger sum of a label against its translate. -/
def helS (m : ℤ → ℝ) (S : Finset ℤ) (j : ℤ) : ℝ := ∑ k ∈ S, (sqrt (m k) - sqrt (m (k - j))) ^ 2

/-- Information for a translate by two is at most sixteen times that for one. -/
theorem shift_two_le (hP : ∀ ω, 0 ≤ P ω) (L : Ω → ℤ) :
    ent (prodW P half) (fun q => L q.1 + (if q.2 then 2 else 0)) - ent P L ≤
      16 * (ent (prodW P half) (fun q => L q.1 + (if q.2 then 1 else 0)) - ent P L) := by
  classical
  set S := univ.image L ∪ univ.image (fun ω => L ω + 1) ∪ univ.image (fun ω => L ω + 2)
  have hS0 : univ.image L ⊆ S := fun k hk => mem_union_left _ (mem_union_left _ hk)
  have hS1 : univ.image (fun ω => L ω + 1) ⊆ S :=
    fun k hk => mem_union_left _ (mem_union_right _ hk)
  have hS2 : univ.image (fun ω => L ω + 2) ⊆ S := fun k hk => mem_union_right _ hk
  rw [ent_shift_eq L 2 S hS0 hS2, ent_shift_eq L 1 S hS0 hS1]
  set m := mass P L
  have hm : ∀ k, 0 ≤ m k := fun k => mass_nonneg hP k
  set a : ℤ → ℝ := fun k => (sqrt (m k) - sqrt (m (k - 1))) ^ 2
  have ha0 : ∀ k, 0 ≤ a k := fun k => sq_nonneg _
  have hout : ∀ k ∉ S, a k = 0 := by
    intro k hk
    have h0 : m k = 0 := mass_eq_zero_of_not_mem P L fun h => hk (hS0 h)
    have h1 : m (k - 1) = 0 := mass_eq_zero_of_not_mem P L fun h => hk (hS1 (by
      obtain ⟨ω, -, hω⟩ := mem_image.mp h
      exact mem_image.mpr ⟨ω, mem_univ _, by rw [hω]; ring⟩))
    simp [a, h0, h1]
  -- shift of the sum of `a`
  have hshift : ∑ k ∈ S, a (k - 1) ≤ ∑ k ∈ S, a k := by
    have e : ∑ k ∈ S, a (k - 1) = ∑ k ∈ S.map (Equiv.subRight (1:ℤ)).toEmbedding, a k := by
      rw [sum_map]; rfl
    rw [e]
    calc ∑ k ∈ S.map (Equiv.subRight (1:ℤ)).toEmbedding, a k
        ≤ ∑ k ∈ S ∪ S.map (Equiv.subRight (1:ℤ)).toEmbedding, a k :=
          sum_le_sum_of_subset_of_nonneg subset_union_right fun k _ _ => ha0 k
      _ = ∑ k ∈ S, a k := by
          refine (sum_subset subset_union_left fun k _ hk => hout k hk).symm
  have hterm : ∀ k, phiF (m k) (m (k - 2)) ≤ 2 * a k + 2 * a (k - 1) := by
    intro k
    refine (phiF_upper (hm k) (hm _)).trans ?_
    simp only [a, show k - 1 - 1 = k - 2 by ring]
    nlinarith [sq_nonneg (sqrt (m k) - 2 * sqrt (m (k - 1)) + sqrt (m (k - 2)))]
  have hlow : ∀ k, a k ≤ 4 * phiF (m k) (m (k - 1)) := by
    intro k; have := phiF_lower (hm k) (hm (k - 1)); simp only [a]; linarith
  calc ∑ k ∈ S, phiF (m k) (m (k - 2)) ≤ ∑ k ∈ S, (2 * a k + 2 * a (k - 1)) :=
        sum_le_sum fun k _ => hterm k
    _ = 2 * ∑ k ∈ S, a k + 2 * ∑ k ∈ S, a (k - 1) := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 4 * ∑ k ∈ S, a k := by linarith
    _ ≤ 4 * ∑ k ∈ S, 4 * phiF (m k) (m (k - 1)) := by
        gcongr with k; exact hlow k
    _ = 16 * ∑ k ∈ S, phiF (m k) (m (k - 1)) := by rw [← mul_sum]; ring

lemma lab_addBit_int {v : ℝ} (hv : 0 < v) (j : ℤ) (b : ℝ) (q : Ω × Bool) :
    ⌊(addBit U (j * v) q + b) / v⌋ = lab U v b q.1 + (if q.2 then j else 0) := by
  unfold addBit lab
  by_cases h : q.2
  · simp only [h, ite_true, mul_one]
    rw [show (U q.1 + j * v + b) / v = (U q.1 + b) / v + j by field_simp; ring, Int.floor_add_intCast]
  · simp [h]

/-- Per shift of the grid: the bit at distance `2v` gives at most sixteen times the
information of the bit at distance `v`, measured at mesh `v`. -/
theorem gridEnt_two_le (hP : ∀ ω, 0 ≤ P ω) {v : ℝ} (hv : 0 < v) (b : ℝ) :
    gridEnt (prodW P half) (addBit U (2 * v)) v b - gridEnt P U v b ≤
      16 * (gridEnt (prodW P half) (addBit U v) v b - gridEnt P U v b) := by
  have h2 : ∀ q, ⌊(addBit U (2 * v) q + b) / v⌋ = lab U v b q.1 + (if q.2 then 2 else 0) := by
    intro q; have := lab_addBit_int (U := U) hv 2 b q; push_cast at this; exact this
  have h1 : ∀ q, ⌊(addBit U v q + b) / v⌋ = lab U v b q.1 + (if q.2 then 1 else 0) := by
    intro q; have := lab_addBit_int (U := U) hv 1 b q; push_cast at this; rwa [one_mul] at this
  unfold gridEnt
  rw [show (fun q => ⌊(addBit U (2 * v) q + b) / v⌋) = _ from funext h2,
    show (fun q => ⌊(addBit U v q + b) / v⌋) = _ from funext h1]
  exact shift_two_le hP (lab U v b)

/-- Bit information at mesh `s` for a bit of size `w`. -/
def bitD (P : Ω → ℝ) (U : Ω → ℝ) (s w : ℝ) : ℝ := avgEnt (prodW P half) (addBit U w) s - avgEnt P U s

theorem bitD_two_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {v : ℝ} (hv : 0 < v) :
    bitD P U v (2 * v) ≤ 16 * bitD P U v v := by
  have hP2 := prodW_half_nonneg hP
  have h12 := prodW_half_sum h1
  have i1 := intervalIntegrable_gridEnt (P := prodW P half) (U := addBit U (2 * v)) hP2 h12 v 0 v
  have i2 := intervalIntegrable_gridEnt (P := prodW P half) (U := addBit U v) hP2 h12 v 0 v
  have i0 := intervalIntegrable_gridEnt (P := P) (U := U) hP h1 v 0 v
  have hmono := intervalIntegral.integral_mono_on hv.le (i1.sub i0) ((i2.sub i0).const_mul 16)
    fun b _ => gridEnt_two_le (U := U) hP hv b
  rw [intervalIntegral.integral_sub i1 i0, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub i2 i0] at hmono
  unfold bitD avgEnt
  rw [← sub_div, ← sub_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hmono hv.le

end
end Okamoto.Info
