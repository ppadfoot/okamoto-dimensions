import Okamoto.Low6
/-!
# Theorem 10, lower certificate: the stopping cells as a partition of the output

The stopping words of cost `m` cut `[0,1)` into the half-open cells `[v(0), v(1))`.  The cell
of a point is computed by the same recursion as the stopping partition, so it changes only
across finitely many breakpoints and has measurable level sets.  The output is labelled by the
cell of `A^{-1} y` on `[0, g)` and by one further cell on `[g, ∞)`.  The joint masses of the
first letter and this label are the first three of the seven masses of the cell, weighted by
`p`, `q`, `p`; on the last cell only the letter `2` occurs.  This gives
`I_* ≥ H(p) - Σ_v E(p a_0(v), q a_1(v), p a_2(v))`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys Golden
open scoped ENNReal

namespace Golden

/-- The stopping cell of cost `m` containing a point. -/
def cellW (g : ℝ) : ℕ → ℝ → Word
  | 0, _ => []
  | 1, y => if y < g then [false] else [true]
  | m + 2, y => if y < g then false :: cellW g (m + 1) (y / g)
      else true :: cellW g m ((y - g) / g ^ 2)

/-- Breakpoints of the stopping cells. -/
def brW (g : ℝ) : ℕ → Finset ℝ
  | 0 => ∅
  | 1 => {g}
  | m + 2 => insert g ((brW g (m + 1)).image (g * ·) ∪ (brW g m).image (fun e => g + g ^ 2 * e))

lemma abs_cross {y z g : ℝ} (h : (y < g ∧ g ≤ z) ∨ (z < g ∧ g ≤ y)) : |z - g| ≤ |y - z| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ z - g), abs_of_neg (by linarith : y - z < 0)]; linarith
  · rw [abs_of_neg (by linarith : z - g < 0), abs_of_pos (by linarith : 0 < y - z)]; linarith

lemma cellW_mem (g : ℝ) (m : ℕ) : ∀ y, cellW g m y ∈ leavesL m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y
    rcases m with _ | _ | m
    · simp [cellW, leavesL]
    · simp only [cellW, leavesL]; split_ifs <;> simp
    · simp only [cellW, leavesL]
      split_ifs
      · exact List.mem_append_left _ (List.mem_map_of_mem (ih (m + 1) (by omega) _))
      · exact List.mem_append_right _ (List.mem_map_of_mem (ih m (by omega) _))

lemma leavesL_nodup : ∀ m, (leavesL m).Nodup := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [leavesL]
    · simp [leavesL]
    · simp only [leavesL]
      refine List.Nodup.append ((ih (m + 1) (by omega)).map List.cons_injective)
        ((ih m (by omega)).map List.cons_injective) ?_
      intro a ha hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, h⟩ := List.mem_map.mp hb
      simp at h

lemma breaks_cellW {g : ℝ} (hg : 0 < g) (m : ℕ) : Breaks (cellW g m) (brW g m) := by
  have hg2 : 0 < g ^ 2 := by positivity
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y z hne
    rcases m with _ | _ | m
    · exact absurd rfl hne
    · refine ⟨g, by simp [brW], ?_⟩
      simp only [cellW] at hne
      by_cases hy : y < g <;> by_cases hz : z < g
      · simp [hy, hz] at hne
      · exact abs_cross (Or.inl ⟨hy, not_lt.mp hz⟩)
      · exact abs_cross (Or.inr ⟨hz, not_lt.mp hy⟩)
      · simp [hy, hz] at hne
    · simp only [cellW] at hne
      by_cases hy : y < g <;> by_cases hz : z < g
      · simp only [hy, hz, if_true, ne_eq, List.cons.injEq, true_and] at hne
        obtain ⟨e, he, hle⟩ := ih (m + 1) (by omega) _ _ hne
        refine ⟨g * e, Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem (g * ·) he)), ?_⟩
        have h1 : z - g * e = g * (z / g - e) := by field_simp
        have h2 : y - z = g * (y / g - z / g) := by field_simp
        rw [h1, h2, abs_mul, abs_mul, abs_of_pos hg]
        exact mul_le_mul_of_nonneg_left hle hg.le
      · exact ⟨g, by simp [brW], abs_cross (Or.inl ⟨hy, not_lt.mp hz⟩)⟩
      · exact ⟨g, by simp [brW], abs_cross (Or.inr ⟨hz, not_lt.mp hy⟩)⟩
      · simp only [hy, hz, if_false, ne_eq, List.cons.injEq, true_and] at hne
        obtain ⟨e, he, hle⟩ := ih m (by omega) _ _ hne
        refine ⟨g + g ^ 2 * e, Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun e => g + g ^ 2 * e) he)), ?_⟩
        have h1 : z - (g + g ^ 2 * e) = g ^ 2 * ((z - g) / g ^ 2 - e) := by field_simp; ring
        have h2 : y - z = g ^ 2 * ((y - g) / g ^ 2 - (z - g) / g ^ 2) := by field_simp; ring
        rw [h1, h2, abs_mul, abs_mul, abs_of_pos hg2]
        exact mul_le_mul_of_nonneg_left hle hg2.le

lemma meas_cons (b : Bool) (c : ℝ → Word) (hc : ∀ w, MeasurableSet {y | c y = w}) (v : Word) :
    MeasurableSet {y | b :: c y = v} := by
  rcases v with _ | ⟨b', w⟩
  · simp
  · by_cases hb : b = b'
    · subst hb; simpa using hc w
    · simp [hb]

lemma meas_cellW {g : ℝ} (m : ℕ) : ∀ v, MeasurableSet {y | cellW g m y = v} := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v
    rcases m with _ | _ | m
    · simp only [cellW]; exact MeasurableSet.const _
    · have : {y | cellW g 1 y = v} = ({y | y < g} ∩ {_y | [false] = v}) ∪
          ({y | ¬ y < g} ∩ {_y | [true] = v}) := by
        ext y; simp only [cellW, mem_ofPred_eq, mem_union, mem_inter_iff]; split_ifs <;> tauto
      rw [this]
      exact ((measurableSet_lt measurable_id measurable_const).inter (MeasurableSet.const _)).union
        ((measurableSet_lt measurable_id measurable_const).compl.inter (MeasurableSet.const _))
    · have : {y | cellW g (m + 2) y = v} =
          ({y | y < g} ∩ ((fun y => y / g) ⁻¹' {y | false :: cellW g (m + 1) y = v})) ∪
          ({y | ¬ y < g} ∩ ((fun y => (y - g) / g ^ 2) ⁻¹' {y | true :: cellW g m y = v})) := by
        ext y; simp only [cellW, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage]
        split_ifs <;> tauto
      rw [this]
      refine ((measurableSet_lt measurable_id measurable_const).inter ?_).union
        ((measurableSet_lt measurable_id measurable_const).compl.inter ?_)
      · exact (meas_cons false _ (ih (m + 1) (by omega)) v).preimage (by fun_prop)
      · exact (meas_cons true _ (ih m (by omega)) v).preimage (by fun_prop)

section geom
variable {g : ℝ} (hg : 0 < g) (hgg : g ^ 2 + g = 1)
include hg hgg

lemma point_mono (v : Word) : point g v 0 ≤ point g v 1 := by
  have hl : 0 ≤ len g v := by
    induction v with
    | nil => simp [len]
    | cons d v ih =>
      cases d
      · simp only [len]; exact mul_nonneg hg.le ih
      · simp only [len]; exact mul_nonneg (sq_nonneg g) ih
  have h := point_len g 0 1 v
  linarith [mul_nonneg hl (show (0:ℝ) ≤ 1 - 0 by norm_num)]

lemma point_U (v : Word) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ point g v t ∧ point g v t ≤ 1 :=
  point_unitG (p := 1/3) (q := 1/3) ⟨hg, hgg, by norm_num, by norm_num, by norm_num⟩ v ⟨ht0, ht1⟩

/-- **The cell of a point.** -/
theorem cellW_iff (m : ℕ) : ∀ v ∈ leavesL m, ∀ y, 0 ≤ y → y < 1 →
    (cellW g m y = v ↔ point g v 0 ≤ y ∧ y < point g v 1) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hg1 : g < 1 := by nlinarith
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv y hy0 hy1
    rcases m with _ | _ | m
    · simp only [leavesL, List.mem_singleton] at hv
      subst hv; simp [cellW, point, hy0, hy1]
    · simp only [leavesL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp only [cellW, point, A]
        by_cases h : y < g <;> simp [h, hy0] <;> linarith
      · simp only [cellW, point, B]
        by_cases h : y < g
        · simp only [h, if_true, List.cons.injEq, Bool.false_eq_true, false_and, false_iff,
            not_and, not_lt]
          intro h'; linarith
        · simp only [h, if_false, true_iff]
          constructor <;> nlinarith
    · simp only [leavesL, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hU := point_U hg hgg w (zero_le_one) le_rfl
        simp only [cellW, point, A]
        by_cases h : y < g
        · simp only [h, if_true, List.cons.injEq, true_and]
          rw [ih (m + 1) (by omega) w hw (y / g) (div_nonneg hy0 hg.le)
            ((div_lt_one hg).mpr h), le_div_iff₀ hg, div_lt_iff₀ hg, mul_comm g, mul_comm g]
        · simp only [h, if_false, List.cons.injEq, Bool.true_eq_false, false_and, false_iff,
            not_and, not_lt]
          intro _; push Not at h; nlinarith [hU.2]
      · have hU := point_U hg hgg w le_rfl zero_le_one
        simp only [cellW, point, B]
        by_cases h : y < g
        · simp only [h, if_true, List.cons.injEq, Bool.false_eq_true, false_and, false_iff,
            not_and, not_lt]
          intro h'; nlinarith [hU.1]
        · push Not at h
          simp only [show ¬ y < g by linarith, if_false, List.cons.injEq, true_and]
          have h0 : 0 ≤ (y - g) / g ^ 2 := div_nonneg (by linarith) hg2.le
          have h1 : (y - g) / g ^ 2 < 1 := by rw [div_lt_one hg2]; linarith
          rw [ih m (by omega) w hw _ h0 h1, le_div_iff₀ hg2, div_lt_iff₀ hg2]
          constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

end geom

/-! ### The label of the output -/

/-- The cells of `[0, g)` (through `A`) and the cell `[g, ∞)`. -/
def cellO (g : ℝ) (m : ℕ) (y : ℝ) : Option ↥((leavesL m).toFinset) :=
  if y < g then some ⟨cellW g m (y / g), List.mem_toFinset.mpr (cellW_mem g m _)⟩ else none

lemma breaks_cellO {g : ℝ} (hg : 0 < g) (m : ℕ) :
    Breaks (cellO g m) (insert g ((brW g m).image (g * ·))) := by
  intro y z hne
  unfold cellO at hne
  by_cases hy : y < g <;> by_cases hz : z < g
  · simp only [hy, hz, if_true, ne_eq, Option.some.injEq, Subtype.mk.injEq] at hne
    obtain ⟨e, he, hle⟩ := breaks_cellW hg m _ _ hne
    refine ⟨g * e, Finset.mem_insert_of_mem (Finset.mem_image_of_mem (g * ·) he), ?_⟩
    have h1 : z - g * e = g * (z / g - e) := by field_simp
    have h2 : y - z = g * (y / g - z / g) := by field_simp
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left hle hg.le
  · exact ⟨g, by simp, abs_cross (Or.inl ⟨hy, not_lt.mp hz⟩)⟩
  · exact ⟨g, by simp, abs_cross (Or.inr ⟨hz, not_lt.mp hy⟩)⟩
  · simp [hy, hz] at hne

lemma meas_cellO {g : ℝ} (m : ℕ) (n : Option ↥((leavesL m).toFinset)) :
    MeasurableSet {y | cellO g m y = n} := by
  rcases n with _ | ⟨v, hv⟩
  · have : {y | cellO g m y = none} = {y | ¬ y < g} := by
      ext y; simp only [cellO, mem_ofPred_eq]; split_ifs <;> simp_all
    rw [this]; exact (measurableSet_lt measurable_id measurable_const).compl
  · have : {y | cellO g m y = some ⟨v, hv⟩} =
        {y | y < g} ∩ ((fun y => y / g) ⁻¹' {y | cellW g m y = v}) := by
      ext y; simp only [cellO, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      split_ifs with h <;> simp [h]
    rw [this]
    exact (measurableSet_lt measurable_id measurable_const).inter
      ((meas_cellW m v).preimage (by fun_prop))

end Golden

/-! ### The joint masses -/

/-- The conditional entropy of a three-point weight. -/
def Φ3 (a b c : ℝ) : ℝ := negMulLog a + negMulLog b + negMulLog c - negMulLog (a + b + c)

section masses
variable {g p : ℝ} (hg : 0 < g) (hgg : g ^ 2 + g = 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
include hg hgg hp0 hp1

/-- Comparing sets on the unit interval. -/
lemma gsys_real_congr {E E' : Set ℝ} (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (h : E ∩ Icc 0 1 = E' ∩ Icc 0 1) :
    (gsys hg hgg hp0 hp1).nu.real E = (gsys hg hgg hp0 hp1).nu.real E' := by
  have hc := (gsys hg hgg hp0 hp1).nu_compl_Icc
  rw [Measure.real, Measure.real, ← measure_inter_conull (s := E) hc,
    ← measure_inter_conull (s := E') hc, h]

lemma gsys_Ioc {a b : ℝ} (hab : a ≤ b) :
    (gsys hg hgg hp0 hp1).nu.real (Ioc a b) = Gcdf hg hgg hp0 hp1 b - Gcdf hg hgg hp0 hp1 a := by
  have : Ioc a b = Iic b \ Iic a := by
    ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
  rw [this, measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic]; rfl

lemma gsys_Ico {a b : ℝ} (hab : a ≤ b) :
    (gsys hg hgg hp0 hp1).nu.real (Ico a b) = Gcdf hg hgg hp0 hp1 b - Gcdf hg hgg hp0 hp1 a := by
  rw [← gsys_Ioc hg hgg hp0 hp1 hab, Measure.real, Measure.real,
    measure_congr (Ico_ae_eq_Ioc' (gsys_noatom hg hgg hp0 hp1 a) (gsys_noatom hg hgg hp0 hp1 b))]

lemma gsys_point (x : ℝ) : (gsys hg hgg hp0 hp1).nu.real {x} = 0 := by
  rw [Measure.real, gsys_noatom, ENNReal.toReal_zero]

variable (m : ℕ)

lemma tl_none0 :
    (gsys hg hgg hp0 hp1).tlim (cellO g m) (dl hp0 hp1 0) none = 0 := by
  unfold tlim
  rw [u0, l0]
  have h := gsys_real_congr hg hgg hp0 hp1 (meas_cellO m none |>.preimage (by fun_prop))
    (measurableSet_singleton 1) (E := {x | cellO g m (0 + g * x) = none}) (E' := {1}) (by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_singleton_iff, cellO]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases h : 0 + g * x < g
        · rw [if_pos h] at h1; simp at h1
        · push Not at h; refine ⟨le_antisymm h3 ?_, h2, h3⟩; nlinarith
      · rintro ⟨rfl, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        rw [if_neg (by linarith)])
  rw [h, gsys_point, mul_zero]

lemma tl_none1 :
    (gsys hg hgg hp0 hp1).tlim (cellO g m) (dl hp0 hp1 1) none = 0 := by
  unfold tlim
  rw [u1, l1]
  have hg1 : 1 / 2 < g := g_half hg hgg
  have h := gsys_real_congr hg hgg hp0 hp1 (meas_cellO m none |>.preimage (by fun_prop))
    (measurableSet_singleton 0) (E := {x | cellO g m (g + (1 - 2 * g) * x) = none}) (E' := {0})
    (by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_singleton_iff, cellO]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases h : g + (1 - 2 * g) * x < g
        · rw [if_pos h] at h1; simp at h1
        · push Not at h; refine ⟨le_antisymm ?_ h2, h2, h3⟩; nlinarith
      · rintro ⟨rfl, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        rw [if_neg (by linarith)])
  rw [h, gsys_point, mul_zero]

section cell
variable {m} (v : Word) (hv : v ∈ (leavesL m).toFinset)

lemma tl_some0 : (gsys hg hgg hp0 hp1).tlim (cellO g m) (dl hp0 hp1 0) (some ⟨v, hv⟩) =
    p * (col g (Gcdf hg hgg hp0 hp1) (point g v 0) (point g v 1)).1 := by
  unfold tlim
  rw [u0, l0, p0]
  congr 1
  have hv' := List.mem_toFinset.mp hv
  have hU := point_U hg hgg v zero_le_one le_rfl
  have hm := point_mono hg hgg v
  simp only [col]
  rw [← gsys_Ico hg hgg hp0 hp1 hm]
  refine gsys_real_congr hg hgg hp0 hp1 ((meas_cellO m _).preimage (by fun_prop))
    measurableSet_Ico ?_
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico, cellO, zero_add]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : g * x < g
    · rw [if_pos h] at h1
      simp only [Option.some.injEq, Subtype.mk.injEq] at h1
      have hx1 : x < 1 := by nlinarith
      rw [mul_div_cancel_left₀ x hg.ne'] at h1
      exact ⟨(cellW_iff hg hgg m v hv' x h2 hx1).mp h1, h2, h3⟩
    · rw [if_neg h] at h1; simp at h1
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hx1 : x < 1 := lt_of_lt_of_le h2 hU.2
    refine ⟨?_, h3, h4⟩
    rw [if_pos (by nlinarith)]
    simp only [Option.some.injEq, Subtype.mk.injEq]
    rw [mul_div_cancel_left₀ x hg.ne']
    exact (cellW_iff hg hgg m v hv' x h3 hx1).mpr ⟨h1, h2⟩

lemma tl_some1 : (gsys hg hgg hp0 hp1).tlim (cellO g m) (dl hp0 hp1 1) (some ⟨v, hv⟩) =
    (1 - 2 * p) * (col g (Gcdf hg hgg hp0 hp1) (point g v 0) (point g v 1)).2.1 := by
  unfold tlim
  rw [u1, l1, p1]
  congr 1
  have hv' := List.mem_toFinset.mp hv
  have hU0 := point_U hg hgg v le_rfl zero_le_one
  have hU1 := point_U hg hgg v zero_le_one le_rfl
  have hm := point_mono hg hgg v
  have hg2 : 0 < g ^ 2 := by positivity
  have hg1 : 1 / 2 < g := g_half hg hgg
  have hab : (1 - point g v 1) / g ^ 2 ≤ (1 - point g v 0) / g ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) hg2.le
  have hinv : (g + 2) * g ^ 2 = 1 := by nlinarith
  have hcol : Gcdf hg hgg hp0 hp1 ((1 - point g v 0) / g ^ 2) -
      Gcdf hg hgg hp0 hp1 ((1 - point g v 1) / g ^ 2) =
      Gcdf hg hgg hp0 hp1 ((g + 2) * point g v 1 - (g + 1)) -
      Gcdf hg hgg hp0 hp1 ((g + 2) * point g v 0 - (g + 1)) := by
    have hs := (Gcdf_fixed hg hgg hp0 hp1).symm
    have e : ∀ t, (1 - t) / g ^ 2 = 1 - ((g + 2) * t - (g + 1)) := fun t => by
      field_simp; linear_combination (t - 1) * hinv
    rw [e, e, hs, hs]; ring
  simp only [col]
  rw [← hcol, ← gsys_Ioc hg hgg hp0 hp1 hab]
  refine gsys_real_congr hg hgg hp0 hp1 ((meas_cellO m _).preimage (by fun_prop))
    measurableSet_Ioc ?_
  have hdiv : ∀ x, (g + (1 - 2 * g) * x) / g = 1 - g ^ 2 * x := fun x => by
    rw [div_eq_iff hg.ne']; linear_combination x * (g - 1) * hgg
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc, cellO]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : g + (1 - 2 * g) * x < g
    · rw [if_pos h] at h1
      simp only [Option.some.injEq, Subtype.mk.injEq] at h1
      rw [hdiv] at h1
      have hx0 : 0 < x := by nlinarith
      have hy0 : 0 ≤ 1 - g ^ 2 * x := by nlinarith
      have hy1 : 1 - g ^ 2 * x < 1 := by nlinarith
      obtain ⟨k1, k2⟩ := (cellW_iff hg hgg m v hv' _ hy0 hy1).mp h1
      refine ⟨⟨?_, ?_⟩, h2, h3⟩
      · rw [div_lt_iff₀ hg2]; linarith
      · rw [le_div_iff₀ hg2]; linarith
    · rw [if_neg h] at h1; simp at h1
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [div_lt_iff₀ hg2] at h1
    rw [le_div_iff₀ hg2] at h2
    have hx0 : 0 < x := by nlinarith
    refine ⟨?_, h3, h4⟩
    rw [if_pos (by nlinarith)]
    simp only [Option.some.injEq, Subtype.mk.injEq]
    rw [hdiv]
    have hy0 : 0 ≤ 1 - g ^ 2 * x := by nlinarith
    have hy1 : 1 - g ^ 2 * x < 1 := by nlinarith
    exact (cellW_iff hg hgg m v hv' _ hy0 hy1).mpr ⟨by linarith, by linarith⟩

lemma tl_some2 : (gsys hg hgg hp0 hp1).tlim (cellO g m) (dl hp0 hp1 2) (some ⟨v, hv⟩) =
    p * (col g (Gcdf hg hgg hp0 hp1) (point g v 0) (point g v 1)).2.2.1 := by
  unfold tlim
  rw [u2, l2, p2]
  congr 1
  have hv' := List.mem_toFinset.mp hv
  have hU0 := point_U hg hgg v le_rfl zero_le_one
  have hU1 := point_U hg hgg v zero_le_one le_rfl
  have hm := point_mono hg hgg v
  have hg1 : 1 / 2 < g := g_half hg hgg
  simp only [col]
  rw [← gsys_Ico hg hgg hp0 hp1 (by linarith : point g v 0 - g ≤ point g v 1 - g)]
  refine gsys_real_congr hg hgg hp0 hp1 ((meas_cellO m _).preimage (by fun_prop))
    measurableSet_Ico ?_
  have hdiv : ∀ x, (1 - g + g * x) / g = g + x := fun x => by
    field_simp; linear_combination -hgg
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico, cellO]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : 1 - g + g * x < g
    · rw [if_pos h] at h1
      simp only [Option.some.injEq, Subtype.mk.injEq] at h1
      rw [hdiv] at h1
      have hy1 : g + x < 1 := by nlinarith
      obtain ⟨k1, k2⟩ := (cellW_iff hg hgg m v hv' _ (by linarith) hy1).mp h1
      exact ⟨⟨by linarith, by linarith⟩, h2, h3⟩
    · rw [if_neg h] at h1; simp at h1
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hy1 : g + x < 1 := by linarith
    refine ⟨?_, h3, h4⟩
    rw [if_pos (by nlinarith)]
    simp only [Option.some.injEq, Subtype.mk.injEq]
    rw [hdiv]
    exact (cellW_iff hg hgg m v hv' _ (by linarith) hy1).mpr ⟨by linarith, by linarith⟩

end cell

/-- **The information bound through the stopping cells.** -/
theorem gsys_Istar_ge :
    negMulLog p + negMulLog (1 - 2 * p) + negMulLog p -
      ((leavesL m).map fun v => Φ3 (p * (act p (1 - 2 * p) v (column p)).1)
        ((1 - 2 * p) * (act p (1 - 2 * p) v (column p)).2.1)
        (p * (act p (1 - 2 * p) v (column p)).2.2.1)).sum ≤ (gsys hg hgg hp0 hp1).Istar := by
  set S := gsys hg hgg hp0 hp1
  have h := S.Istar_ge_cells (gsys_noatom hg hgg hp0 hp1) (cellO g m) (meas_cellO m) _
    (breaks_cellO hg m)
  have hHp : S.Hp = negMulLog p + negMulLog (1 - 2 * p) + negMulLog p := by
    rw [AffSys.Hp, sum_letters hp0 hp1, p0, p1, p2]
  have hΦ : Φc (S.tlim (cellO g m)) = ((leavesL m).map fun v => Φ3 (p * (act p (1 - 2 * p) v
      (column p)).1) ((1 - 2 * p) * (act p (1 - 2 * p) v (column p)).2.1)
      (p * (act p (1 - 2 * p) v (column p)).2.2.1)).sum := by
    rw [Φc, Fintype.sum_option]
    have hnone : (∑ i, negMulLog (S.tlim (cellO g m) i none)) -
        negMulLog (∑ i, S.tlim (cellO g m) i none) = 0 := by
      rw [sum_letters hp0 hp1, sum_letters hp0 hp1, tl_none0, tl_none1]
      simp
    rw [hnone, zero_add, ← List.sum_toFinset _ (leavesL_nodup m)]
    rw [← Finset.sum_coe_sort (leavesL m).toFinset]
    refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ => ?_
    rw [sum_letters hp0 hp1, sum_letters hp0 hp1, tl_some0, tl_some1, tl_some2,
      gsys_col hg hgg hp0 hp1 v, Φ3]
  rw [hHp, hΦ] at h
  exact h

end masses
end
end Okamoto
