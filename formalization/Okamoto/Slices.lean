import Okamoto.DimTools
import Mathlib.Analysis.Subadditive
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Multiplicities of vertical intervals and horizontal slices

`mcount a n y` counts the words of length `n` whose vertical interval contains
`y`, and `Lmax a n` is its maximum. The rate `lrate a = lim log Lmax / n` gives
the largest Hausdorff dimension of a horizontal slice (Theorem 16). -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- Signed slope of a vertical word map. -/
def sl (a : ℝ) : Block → ℝ
  | [] => 1
  | i::w => coeff a i * sl a w

lemma vert_affine (a : ℝ) (i : Digit) (y : ℝ) : vert a i y = vert a i 0 + coeff a i * y := by
  fin_cases i <;> simp [vert, coeff] <;> ring

lemma V_affine (a : ℝ) (w : Block) (x : ℝ) : V a w x = V a w 0 + sl a w * x := by
  induction w with
  | nil => simp [V, sl]
  | cons i w ih =>
    simp only [V, sl]
    rw [vert_affine a i (V a w x), vert_affine a i (V a w 0), ih]
    ring

lemma scale_eq_abs (a : ℝ) (w : Block) : scale a w = |sl a w| := by
  induction w with
  | nil => simp [scale, sl]
  | cons i w ih => simp only [scale, sl, ih, abs_mul]

lemma coeff_ne {a : ℝ} (ha : 0 < a) (hh : a ≠ 1/2) (i : Digit) : coeff a i ≠ 0 := by
  unfold coeff; split_ifs
  · intro h; apply hh; linarith
  · exact ha.ne'

lemma sl_ne {a : ℝ} (ha : 0 < a) (hh : a ≠ 1/2) (w : Block) : sl a w ≠ 0 := by
  induction w with
  | nil => simp [sl]
  | cons i w ih => exact mul_ne_zero (coeff_ne ha hh i) ih

lemma continuous_V_x (a : ℝ) (w : Block) : Continuous (V a w) := by
  have : V a w = fun x => V a w 0 + sl a w * x := funext (V_affine a w)
  rw [this]; fun_prop

/-- The vertical interval of a word. -/
def J (a : ℝ) (w : Block) : Set ℝ := Icc (low a w) (low a w + scale a w)

lemma V_image (a : ℝ) (w : Block) : V a w '' I = J a w := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩; exact V_bounds a w ht
  · intro y hy
    have hc := (continuous_V_x a w).continuousOn (s := uIcc 0 1)
    have hu : uIcc (V a w 0) (V a w 1) = J a w := by
      rw [J, ← V_ends, uIcc]; rfl
    rw [← hu] at hy
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hc hy
    exact ⟨t, by simpa [uIcc_of_le zero_le_one] using ht, rfl⟩

lemma mem_J_iff (a : ℝ) (w : Block) (y : ℝ) : y ∈ J a w ↔ ∃ t ∈ I, V a w t = y := by
  rw [← V_image]; rfl

lemma measurableSet_J (a : ℝ) (w : Block) : MeasurableSet (J a w) := measurableSet_Icc

lemma low_mem_J (a : ℝ) (w : Block) : low a w ∈ J a w :=
  ⟨le_rfl, le_add_of_nonneg_right (scale_nonneg a w)⟩

open Classical in
/-- Number of words of length `n` whose vertical interval contains `y`. -/
def mcount (a : ℝ) (n : ℕ) (y : ℝ) : ℕ := ((words n).filter (fun w => y ∈ J a w)).card

/-- The largest multiplicity at length `n`, attained at a left endpoint. -/
def Lmax (a : ℝ) (n : ℕ) : ℕ := (words n).sup (fun w => mcount a n (low a w))

variable {a : ℝ}

lemma mcount_le_Lmax (n : ℕ) (y : ℝ) : mcount a n y ≤ Lmax a n := by
  classical
  set F := (words n).filter (fun w => y ∈ J a w)
  rcases F.eq_empty_or_nonempty with he | hne
  · simp [mcount, F, he]
  obtain ⟨w0, hw0, hmax⟩ := F.exists_max_image (low a) hne
  have hw0' := Finset.mem_filter.mp hw0
  calc mcount a n y = F.card := rfl
    _ ≤ mcount a n (low a w0) := by
        apply Finset.card_le_card
        intro w hw
        have hw' := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hw'.1, hmax w hw, hw0'.2.1.trans hw'.2.2⟩
    _ ≤ Lmax a n := Finset.le_sup (f := fun w => mcount a n (low a w)) hw0'.1

lemma exists_Lmax (n : ℕ) : ∃ w ∈ words n, mcount a n (low a w) = Lmax a n := by
  obtain ⟨w, hw, h⟩ := Finset.exists_mem_eq_sup (words n)
    ⟨List.replicate n 0, by simp⟩ (fun w => mcount a n (low a w))
  exact ⟨w, hw, h.symm⟩

lemma one_le_mcount_low {n : ℕ} {w : Block} (hw : w ∈ words n) : 1 ≤ mcount a n (low a w) := by
  classical
  exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, low_mem_J a w⟩⟩

lemma one_le_Lmax (n : ℕ) : 1 ≤ Lmax a n := by
  have hw : List.replicate n (0:Digit) ∈ words n := by simp
  exact (one_le_mcount_low hw).trans (Finset.le_sup (f := fun w => mcount a n (low a w)) hw)

lemma Lmax_le (n : ℕ) : Lmax a n ≤ 3^n := by
  classical
  apply Finset.sup_le
  intro w _
  exact (Finset.card_filter_le _ _).trans (card_words n).le

lemma words_add_split {n k : ℕ} {w : Block} (hw : w ∈ words (n+k)) :
    w.take n ∈ words n ∧ w.drop n ∈ words k ∧ w = w.take n ++ w.drop n := by
  rw [mem_words] at hw
  refine ⟨?_, ?_, (List.take_append_drop n w).symm⟩
  · rw [mem_words, List.length_take]; omega
  · rw [mem_words, List.length_drop]; omega

variable (ha : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2)

include ha ha1 in
lemma mem_J_append {u v : Block} {y : ℝ} (h : y ∈ J a (u ++ v)) : y ∈ J a u := by
  rw [mem_J_iff] at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  rw [V_append]
  exact ⟨V a v t, V_mem ha ha1 v ht, rfl⟩

include ha ha1 in
lemma J_sub (w : Block) : J a w ⊆ I := by
  intro y hy
  have h0 := V_mem ha ha1 w (show (0:ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
  have h1 := V_mem ha ha1 w (show (1:ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩)
  have he := V_ends a w
  refine ⟨(low_nonneg ha ha1 w).trans hy.1, hy.2.trans ?_⟩
  rw [← he]; exact max_le h0.2 h1.2

include ha hh in
open Classical in
/-- For a fixed prefix, the extensions hitting `y` are at most `Lmax`. -/
lemma card_ext_le (u : Block) (k : ℕ) (y : ℝ) :
    ((words k).filter (fun v => y ∈ J a (u ++ v))).card ≤ Lmax a k := by
  set z0 := (y - V a u 0) / sl a u with hz0
  have hz : ∀ t, V a u t = y ↔ t = z0 := by
    intro t
    rw [V_affine, hz0, eq_div_iff (sl_ne ha hh u)]
    constructor <;> intro h <;> linarith
  calc ((words k).filter (fun v => y ∈ J a (u ++ v))).card
      = ((words k).filter (fun v => z0 ∈ J a v)).card := by
        congr 1
        apply Finset.filter_congr
        intro v _
        rw [mem_J_iff, mem_J_iff]
        simp only [V_append]
        constructor
        · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (hz _).mp h⟩
        · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (hz _).mpr h⟩
    _ = mcount a k z0 := by unfold mcount; congr
    _ ≤ Lmax a k := mcount_le_Lmax k z0

include ha ha1 hh in
lemma mcount_add_le (n k : ℕ) (y : ℝ) : mcount a (n+k) y ≤ mcount a n y * Lmax a k := by
  classical
  set F := (words n).filter (fun u => y ∈ J a u)
  set G := fun u => ((words k).filter (fun v => y ∈ J a (u ++ v))).image (fun v => u ++ v)
  calc mcount a (n+k) y = ((words (n+k)).filter (fun w => y ∈ J a w)).card := rfl
    _ ≤ (F.biUnion G).card := by
        apply Finset.card_le_card
        intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
        obtain ⟨hu, hv, he⟩ := words_add_split hw1
        rw [he] at hw2
        refine Finset.mem_biUnion.mpr ⟨w.take n, Finset.mem_filter.mpr ⟨hu, mem_J_append ha ha1 hw2⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨w.drop n, Finset.mem_filter.mpr ⟨hv, hw2⟩, he.symm⟩
    _ ≤ ∑ u ∈ F, (G u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ F, Lmax a k := Finset.sum_le_sum fun u _ =>
        Finset.card_image_le.trans (card_ext_le ha hh u k y)
    _ = mcount a n y * Lmax a k := by rw [Finset.sum_const, smul_eq_mul]; rfl

include ha ha1 hh in
lemma Lmax_add_le (n k : ℕ) : Lmax a (n+k) ≤ Lmax a n * Lmax a k := by
  obtain ⟨w, _, h⟩ := exists_Lmax (a := a) (n+k)
  rw [← h]
  exact (mcount_add_le ha ha1 hh n k _).trans (Nat.mul_le_mul_right _ (mcount_le_Lmax n _))

/-! ## The rate -/

/-- `lrate a = inf_n log Lmax a n / n`, the logarithm of `ρ`. -/
def lrate (a : ℝ) : ℝ := sInf ((fun n : ℕ => log (Lmax a n) / n) '' Ici 1)

/-- The growth constant `ρ = inf_n (Lmax a n)^(1/n)`. -/
def rhoA (a : ℝ) : ℝ := exp (lrate a)

lemma Lmax_pos' (n : ℕ) : (0:ℝ) < Lmax a n := by exact_mod_cast one_le_Lmax n

include ha ha1 hh in
lemma subadditive_log : Subadditive (fun n => log (Lmax a n)) := by
  intro m n
  simp only
  rw [← log_mul (Lmax_pos' m).ne' (Lmax_pos' n).ne']
  exact log_le_log (Lmax_pos' _) (by exact_mod_cast Lmax_add_le ha ha1 hh m n)

lemma log_Lmax_div_nonneg (n : ℕ) : 0 ≤ log (Lmax a n) / n := by
  have : (1:ℝ) ≤ Lmax a n := by exact_mod_cast one_le_Lmax n
  exact div_nonneg (log_nonneg this) (Nat.cast_nonneg n)

lemma bdd_log : BddBelow (Set.range fun n : ℕ => log (Lmax a n) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact log_Lmax_div_nonneg n⟩

include ha ha1 hh in
lemma lrate_eq : lrate a = (subadditive_log ha ha1 hh).lim := by
  rw [Subadditive.lim]; rfl

include ha ha1 hh in
theorem lrate_tendsto : Tendsto (fun n : ℕ => log (Lmax a n) / n) atTop (𝓝 (lrate a)) := by
  rw [lrate_eq ha ha1 hh]; exact (subadditive_log ha ha1 hh).tendsto_lim bdd_log

include ha ha1 hh in
lemma lrate_le {n : ℕ} (hn : n ≠ 0) : lrate a ≤ log (Lmax a n) / n := by
  rw [lrate_eq ha ha1 hh]; exact (subadditive_log ha ha1 hh).lim_le_div bdd_log hn

lemma lrate_le_log3 : lrate a ≤ log 3 := by
  refine csInf_le_of_le (b := log (Lmax a 1) / (1:ℕ)) ⟨0, ?_⟩ ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  · rintro _ ⟨n, _, rfl⟩; exact log_Lmax_div_nonneg n
  · simp only [Nat.cast_one, div_one]
    exact log_le_log (Lmax_pos' 1) (by exact_mod_cast (Lmax_le (a := a) 1).trans (by norm_num))

lemma lrate_nonneg : 0 ≤ lrate a :=
  le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ (by
    rintro _ ⟨n, _, rfl⟩; exact log_Lmax_div_nonneg n)

include ha ha1 hh in
/-- Every rate above `lrate` bounds `Lmax` up to a constant. -/
lemma Lmax_le_pow {b : ℝ} (hb0 : 0 < b) (hb : lrate a < log b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (Lmax a n : ℝ) ≤ C * b^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((lrate_tendsto ha ha1 hh).eventually (gt_mem_nhds hb))
  have hb1 : 1 ≤ b := by
    by_contra h; push Not at h
    linarith [log_neg hb0 h, lrate_nonneg (a := a)]
  refine ⟨3^N, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · calc (Lmax a n : ℝ) ≤ 3^n := by exact_mod_cast Lmax_le n
      _ ≤ 3^N := pow_le_pow_right₀ (by norm_num) hn.le
      _ ≤ 3^N * b^n := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb1)
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      calc (Lmax a 0 : ℝ) ≤ 3^0 := by exact_mod_cast Lmax_le 0
        _ ≤ 3^N * b^0 := by simp; exact one_le_pow₀ (by norm_num)
    have h := hN n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast h0
    rw [div_lt_iff₀ hn0] at h
    have : (Lmax a n : ℝ) ≤ b^n := by
      rw [← exp_log (Lmax_pos' n), ← exp_log (pow_pos hb0 n), log_pow]
      exact exp_le_exp.mpr (by linarith)
    exact this.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

/-! ## Total length and the lower bound `Z^n ≤ Lmax` -/

include ha ha1 in
lemma sum_indicator_le (n : ℕ) (y : ℝ) :
    ∑ w ∈ words n, (J a w).indicator (fun _ => (1:ℝ≥0∞)) y ≤
      (Lmax a n : ℝ≥0∞) * I.indicator (fun _ => (1:ℝ≥0∞)) y := by
  classical
  by_cases hy : y ∈ I
  · rw [indicator_of_mem hy, mul_one]
    calc ∑ w ∈ words n, (J a w).indicator (fun _ => (1:ℝ≥0∞)) y
        = ((mcount a n y : ℕ) : ℝ≥0∞) := by
          unfold mcount
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h : y ∈ J a w <;> simp [h]
      _ ≤ Lmax a n := by exact_mod_cast mcount_le_Lmax n y
  · rw [indicator_of_notMem hy, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun w _ =>
      indicator_of_notMem (fun h => hy (J_sub ha ha1 w h)) _)

include ha ha1 in
theorem total_le_Lmax (ha12 : 1/2 < a) (n : ℕ) : (4*a-1)^n ≤ (Lmax a n : ℝ) := by
  have hint := lintegral_mono (μ := volume) (sum_indicator_le ha ha1 n)
  rw [lintegral_finsetSum' _ (fun w _ =>
      (measurable_const.indicator (measurableSet_J a w)).aemeasurable),
    lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc)] at hint
  simp only [J, lintegral_indicator_const measurableSet_Icc, one_mul,
    Real.volume_Icc, add_sub_cancel_left, sub_zero, ENNReal.ofReal_one, mul_one] at hint
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => scale_nonneg a w), total_scale ha12 n,
    ← ENNReal.ofReal_natCast] at hint
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hint

include ha ha1 hh in
theorem log_Z_le_lrate (ha12 : 1/2 < a) : log (4*a-1) ≤ lrate a := by
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', mul_comm, ← log_pow]
  exact log_le_log (pow_pos (by linarith) n) (total_le_Lmax ha ha1 ha12 n)

/-! ## Horizontal slices -/

/-- The level set of Okamoto's function at height `y`. -/
def slice (a y : ℝ) : Set ℝ := {x | x ∈ I ∧ fn a x = y}

lemma H_image_sub (w : Block) :
    H w '' I ⊆ Icc (idx w * mesh w.length) ((idx w + 1) * mesh w.length) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [H_eq]
  have hm := (mesh_pos w.length).le
  constructor <;> nlinarith [ht.1, ht.2]

lemma ediam_H_image (w : Block) : EMetric.diam (H w '' I) ≤ ENNReal.ofReal (mesh w.length) := by
  refine (EMetric.diam_mono (H_image_sub w)).trans ?_
  change Metric.ediam _ ≤ _
  rw [Real.ediam_Icc]
  apply le_of_eq; congr 1; ring

include ha ha1 in
open Classical in
lemma slice_sub (n : ℕ) (y : ℝ) :
    slice a y ⊆ ⋃ w ∈ (words n).filter (fun w => y ∈ J a w), H w '' I := by
  rintro x ⟨hx, rfl⟩
  obtain ⟨w, hw, t, ht, rfl⟩ := H_surj n hx
  refine mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, ⟨t, ht, rfl⟩⟩
  rw [fn_word ha ha1 w ht, mem_J_iff]
  exact ⟨fn a t, fn_mem ha ha1 ht, rfl⟩

include ha ha1 hh in
/-- Every horizontal slice has dimension at most `lrate a / log 3`. -/
theorem slice_dim_le (y : ℝ) : dimH (slice a y) ≤ ENNReal.ofReal (lrate a / log 3) := by
  classical
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set b := exp (lrate a + ε * log 3)
  have hb : lrate a < log b := by
    rw [log_exp]; have : (0:ℝ) < ε := hε; nlinarith
  obtain ⟨C, _, hC⟩ := Lmax_le_pow ha ha1 hh (exp_pos _) hb
  have hb1 : 1 ≤ b := one_le_exp (by have : (0:ℝ) < ε := hε; nlinarith [lrate_nonneg (a := a)])
  have key := dimH_le_of_counts (E := slice a y) (b := b) (q := 1/3) (C := C) hb1
    (by norm_num) (by norm_num) (fun n => by
      set F := (words n).filter (fun w => y ∈ J a w)
      refine ⟨F.card, fun i => H (F.equivFin.symm i) '' I, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨w, hw, hx⟩ := mem_iUnion₂.mp (slice_sub ha ha1 n y hx)
        exact mem_iUnion.mpr ⟨F.equivFin ⟨w, hw⟩, by simpa using hx⟩
      · calc (F.card : ℝ) = mcount a n y := rfl
          _ ≤ Lmax a n := by exact_mod_cast mcount_le_Lmax n y
          _ ≤ C * b^n := hC n
      · intro i
        have hl : (F.equivFin.symm i).val.length = n := mem_words.mp
          (Finset.mem_filter.mp (F.equivFin.symm i).2).1
        refine (ediam_H_image _).trans ?_
        rw [hl, mesh, one_div_pow])
  rw [show log b / log (1 / (1/3)) = lrate a / log 3 + ε by
    rw [log_exp, one_div_one_div]; field_simp] at key
  rwa [ENNReal.ofReal_add (div_nonneg lrate_nonneg hl3.le) ε.coe_nonneg,
    ENNReal.ofReal_coe_nnreal] at key

end
end Okamoto
