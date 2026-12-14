import Okamoto.GridMix
import Mathlib.Analysis.Convex.Integral

/-! # The error-flag estimate (Section 3)

If `|U - V| ≤ e` with `e ≤ (2/3) s`, the averaged grid entropies at mesh `s`
differ by at most `h3 (e/s)`, where `h3 t` is the entropy of the law
`(1 - t, t/2, t/2)`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral

/-- Entropy of the law `(1 - t, t/2, t/2)`. -/
def h3 (t : ℝ) : ℝ := negMulLog (1 - t) + 2 * negMulLog (t / 2)

lemma h3_zero : h3 0 = 0 := by simp [h3]

lemma continuous_h3 : Continuous h3 := by unfold h3; fun_prop

lemma h3_concave : ConcaveOn ℝ (Set.Icc 0 1) h3 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have c1 := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by linarith [hx.2] : (0:ℝ) ≤ 1 - x))
    (Set.mem_Ici.mpr (by linarith [hy.2] : (0:ℝ) ≤ 1 - y)) ha hb hab
  have c2 := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by linarith [hx.1] : (0:ℝ) ≤ x / 2))
    (Set.mem_Ici.mpr (by linarith [hy.1] : (0:ℝ) ≤ y / 2)) ha hb hab
  simp only [smul_eq_mul] at c1 c2 ⊢
  have e1 : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by linear_combination hab
  have e2 : a * (x / 2) + b * (y / 2) = (a * x + b * y) / 2 := by ring
  rw [e1] at c1; rw [e2] at c2
  unfold h3; nlinarith

lemma negMulLog_le_third (x : ℝ) (hx : 0 ≤ x) : negMulLog x ≤ x * log 3 + 1/3 - x := by
  rcases hx.lt_or_eq with h | h
  · have hpos : (0:ℝ) < 1 / (3 * x) := by positivity
    have hl := log_le_sub_one_of_pos hpos
    have h3x : (3:ℝ) * x ≠ 0 := by positivity
    rw [log_div one_ne_zero h3x, log_one, log_mul (by norm_num) h.ne'] at hl
    rw [negMulLog]
    have : x * (1 / (3 * x)) = 1/3 := by field_simp
    nlinarith
  · rw [← h]; simp

lemma h3_le_log3 {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : h3 t ≤ log 3 := by
  have a1 := negMulLog_le_third (1 - t) (by linarith [ht.2])
  have a2 := negMulLog_le_third (t / 2) (by linarith [ht.1])
  unfold h3; nlinarith

lemma h3_two_thirds : h3 (2/3) = log 3 := by
  have : negMulLog (1/3) = log 3 / 3 := by rw [negMulLog, one_div, log_inv]; ring
  unfold h3
  rw [show (1:ℝ) - 2/3 = 1/3 by norm_num, show (2/3:ℝ)/2 = 1/3 by norm_num, this]; ring

/-- `h3` is nondecreasing on `[0, 2/3]`. -/
lemma h3_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2/3) : h3 x ≤ h3 y := by
  rcases eq_or_lt_of_le hxy with he | hlt
  · rw [he]
  have hx23 : x < 2/3 := hlt.trans_le hy
  set l := (2/3 - y) / (2/3 - x)
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
  have hl1 : l ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hlx : l * (2/3 - x) = 2/3 - y := div_mul_cancel₀ _ (by linarith)
  have hy' : y = l * x + (1 - l) * (2/3) := by linear_combination hlx
  have hc := h3_concave.2 (x := x) (y := 2/3) ⟨hx, by linarith⟩ ⟨by norm_num, by norm_num⟩
    hl0 (by linarith : 0 ≤ 1 - l) (by ring)
  simp only [smul_eq_mul] at hc
  rw [← hy'] at hc
  have := h3_le_log3 (t := x) ⟨hx, by linarith⟩
  rw [h3_two_thirds] at hc
  nlinarith

variable {Ω : Type*} [Fintype Ω]

/-- Entropy over any finite set of values containing the range. -/
lemma ent_eq_sum_of_subset {β : Type*} [DecidableEq β] {P : Ω → ℝ} {X : Ω → β} (s : Finset β)
    (hs : univ.image X ⊆ s) : ent P X = ∑ a ∈ s, negMulLog (mass P X a) := by
  rw [ent]
  refine sum_subset hs fun a _ ha => ?_
  have : mass P X a = 0 := by
    rw [mass]
    refine sum_eq_zero fun ω hω => absurd ?_ ha
    rw [← (mem_filter.mp hω).2]; exact mem_image_of_mem X (mem_univ ω)
  rw [this, negMulLog_zero]

lemma sum_mass_of_subset {β : Type*} [DecidableEq β] {P : Ω → ℝ} {X : Ω → β} (s : Finset β)
    (hs : univ.image X ⊆ s) : ∑ a ∈ s, mass P X a = ∑ ω, P ω := by
  rw [← sum_mass P X]
  refine (sum_subset hs fun a _ ha => ?_).symm
  rw [mass]; refine sum_eq_zero fun ω hω => absurd ?_ ha
  rw [← (mem_filter.mp hω).2]; exact mem_image_of_mem X (mem_univ ω)

/-- Entropy of a variable in `{-1, 0, 1}` that is nonzero with probability `t`. -/
lemma ent_le_h3 {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {D : Ω → ℤ}
    (hD : ∀ ω, D ω = -1 ∨ D ω = 0 ∨ D ω = 1) :
    ent P D ≤ h3 (∑ ω, P ω * (if D ω = 0 then 0 else 1)) := by
  have hsub : univ.image D ⊆ {-1, 0, 1} := by
    intro a ha
    obtain ⟨ω, _, rfl⟩ := mem_image.mp ha
    rcases hD ω with h | h | h <;> simp [h]
  have h3s : ∀ f : ℤ → ℝ, ∑ a ∈ ({-1, 0, 1} : Finset ℤ), f a = f (-1) + f 0 + f 1 := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have htot := sum_mass_of_subset (P := P) _ hsub
  rw [h3s, h1] at htot
  have ht0 : ∑ ω, P ω * (if D ω = 0 then 0 else 1) = ∑ ω, P ω - mass P D 0 := by
    rw [mass, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  have ht : ∑ ω, P ω * (if D ω = 0 then 0 else 1) = mass P D (-1) + mass P D 1 := by
    rw [ht0, h1]; linarith
  rw [ent_eq_sum_of_subset _ hsub, h3s, ht]
  have hc := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (mass_nonneg (X := D) hP (-1)))
    (Set.mem_Ici.mpr (mass_nonneg (X := D) hP 1)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have e : 1 - (mass P D (-1) + mass P D 1) = mass P D 0 := by linarith
  unfold h3
  rw [e, show (mass P D (-1) + mass P D 1) / 2 = 1/2 * mass P D (-1) + 1/2 * mass P D 1 by ring]
  linarith

/-- Jensen's inequality for interval averages. -/
lemma jensen_interval {g f : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hg : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hgc : ContinuousOn g (Set.Icc 0 1)) (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1)
    (hfi : IntervalIntegrable f volume 0 s) (hgi : IntervalIntegrable (g ∘ f) volume 0 s) :
    (∫ b in (0:ℝ)..s, g (f b)) / s ≤ g ((∫ b in (0:ℝ)..s, f b) / s) := by
  have h := hg.le_map_set_average (μ := volume) (t := Set.Ioc 0 s) hgc isClosed_Icc
    (by simp [Real.volume_Ioc, hs]) (by simp) (Filter.Eventually.of_forall fun b => hf b) hfi.1 hgi.1
  rw [setAverage_eq, setAverage_eq] at h
  simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs.le] at h
  rw [← intervalIntegral.integral_of_le hs.le, ← intervalIntegral.integral_of_le hs.le,
    smul_eq_mul, smul_eq_mul] at h
  rw [div_eq_inv_mul, div_eq_inv_mul]; exact h

variable {P : Ω → ℝ} {U V : Ω → ℝ}

lemma floor_diff_three {x y : ℝ} (h : |x - y| ≤ 1) :
    ⌊x⌋ - ⌊y⌋ = -1 ∨ ⌊x⌋ - ⌊y⌋ = 0 ∨ ⌊x⌋ - ⌊y⌋ = 1 := by
  rw [abs_le] at h
  have a1 := Int.floor_mono (show y - 1 ≤ x by linarith)
  have a2 := Int.floor_mono (show x ≤ y + 1 by linarith)
  rw [Int.floor_sub_one] at a1
  rw [Int.floor_add_one] at a2
  omega

/-- Indicator that the two grid labels differ. -/
def diffI (U V : Ω → ℝ) (s b : ℝ) (ω : Ω) : ℝ := if lab U s b ω = lab V s b ω then 0 else 1

lemma gridEnt_diff_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s)
    (hUV : ∀ ω, |U ω - V ω| ≤ s) (b : ℝ) :
    gridEnt P U s b ≤ gridEnt P V s b + h3 (∑ ω, P ω * diffI U V s b ω) := by
  set D : Ω → ℤ := fun ω => lab U s b ω - lab V s b ω
  have hD : ∀ ω, D ω = -1 ∨ D ω = 0 ∨ D ω = 1 := by
    intro ω
    apply floor_diff_three
    rw [show (U ω + b) / s - (V ω + b) / s = (U ω - V ω) / s by field_simp; ring, abs_div,
      abs_of_pos hs, div_le_one hs]
    exact hUV ω
  have e1 : ent P (pr (lab U s b) (lab V s b)) = ent P (pr (lab V s b) D) :=
    ent_congr fun ω ω' => by simp only [pr, Prod.mk.injEq, D]; omega
  have h2 := ent_pr_le (X := lab V s b) (Y := D) hP h1
  have h3' := ent_le_h3 hP h1 hD
  have hle := ent_le_pr (X := lab U s b) (Y := lab V s b) hP
  have hsame : ∑ ω, P ω * (if D ω = 0 then 0 else 1) = ∑ ω, P ω * diffI U V s b ω := by
    refine sum_congr rfl fun ω _ => ?_
    simp only [D, diffI, sub_eq_zero]
  rw [hsame] at h3'
  rw [gridEnt_eq_lab, gridEnt_eq_lab]
  linarith

lemma integral_diffI {u v s : ℝ} (hs : 0 < s) (huv : |u - v| ≤ s) :
    ∫ b in (0:ℝ)..s, (if ⌊(u + b) / s⌋ = ⌊(v + b) / s⌋ then (0:ℝ) else 1) = |u - v| := by
  rcases le_total v u with h | h
  · have hδ : u - v ≤ s := by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at huv
    have := integral_cut hs (sub_nonneg.mpr h) hδ v
    rw [abs_of_nonneg (sub_nonneg.mpr h), ← this]
    refine intervalIntegral.integral_congr fun b _ => ?_
    show (if ⌊(u + b) / s⌋ = ⌊(v + b) / s⌋ then (0:ℝ) else 1) =
      (if ⌊(v + (u - v) + b) / s⌋ = ⌊(v + b) / s⌋ then (0:ℝ) else 1)
    rw [show v + (u - v) + b = u + b by ring]
  · have hδ : v - u ≤ s := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at huv
    have := integral_cut hs (sub_nonneg.mpr h) hδ u
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← this]
    refine intervalIntegral.integral_congr fun b _ => ?_
    show (if ⌊(u + b) / s⌋ = ⌊(v + b) / s⌋ then (0:ℝ) else 1) =
      (if ⌊(u + (v - u) + b) / s⌋ = ⌊(u + b) / s⌋ then (0:ℝ) else 1)
    rw [show u + (v - u) + b = v + b by ring]
    by_cases hc : ⌊(u + b) / s⌋ = ⌊(v + b) / s⌋
    · rw [if_pos hc, if_pos hc.symm]
    · rw [if_neg hc, if_neg (Ne.symm hc)]

lemma h3_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ h3 t := by
  unfold h3
  have := negMulLog_nonneg (show 0 ≤ 1 - t by linarith [ht.2]) (show 1 - t ≤ 1 by linarith [ht.1])
  have := negMulLog_nonneg (show 0 ≤ t / 2 by linarith [ht.1]) (show t / 2 ≤ 1 by linarith [ht.2])
  linarith

/-- The error-flag estimate: `|𝓗_s U - 𝓗_s V| ≤ h3 (e/s)` when `|U - V| ≤ e ≤ (2/3) s`. -/
theorem avgEnt_error (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s e : ℝ} (hs : 0 < s)
    (he0 : 0 ≤ e) (hes : e ≤ 2/3 * s) (hUV : ∀ ω, |U ω - V ω| ≤ e) :
    |avgEnt P U s - avgEnt P V s| ≤ h3 (e / s) := by
  have hUVs : ∀ ω, |U ω - V ω| ≤ s := fun ω => (hUV ω).trans (by linarith)
  set t : ℝ → ℝ := fun b => ∑ ω, P ω * diffI U V s b ω
  have hdiffI_meas : ∀ ω, Measurable fun b => diffI U V s b ω := fun ω =>
    Measurable.ite (measurableSet_floor_eq _ _ _) measurable_const measurable_const
  have ht_meas : Measurable t := Finset.measurable_sum _ fun ω _ =>
    measurable_const.mul (hdiffI_meas ω)
  have hdi01 : ∀ b ω, 0 ≤ diffI U V s b ω ∧ diffI U V s b ω ≤ 1 := fun b ω => by
    unfold diffI; split_ifs <;> norm_num
  have ht01 : ∀ b, t b ∈ Set.Icc (0:ℝ) 1 := by
    intro b
    refine ⟨sum_nonneg fun ω _ => mul_nonneg (hP ω) (hdi01 b ω).1, ?_⟩
    calc t b ≤ ∑ ω, P ω * 1 := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hdi01 b ω).2 (hP ω)
      _ = 1 := by simp [h1]
  have hti : ∀ c d, IntervalIntegrable t volume c d := fun c d =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' ht_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun b => by
        show ‖t b‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (ht01 b).1]; exact (ht01 b).2)
  have hgti : ∀ c d, IntervalIntegrable (h3 ∘ t) volume c d := fun c d =>
    (intervalIntegrable_const (c := log 3)).mono_fun'
      (continuous_h3.measurable.comp ht_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun b => by
        show ‖h3 (t b)‖ ≤ log 3
        rw [Real.norm_eq_abs, abs_of_nonneg (h3_nonneg (ht01 b))]; exact h3_le_log3 (ht01 b))
  have hdiffI_int : ∀ ω, IntervalIntegrable (fun b => diffI U V s b ω) volume 0 s := fun ω =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (hdiffI_meas ω).aestronglyMeasurable
      (Filter.Eventually.of_forall fun b => by
        show ‖diffI U V s b ω‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hdi01 b ω).1]; exact (hdi01 b ω).2)
  have hint_t : (∫ b in (0:ℝ)..s, t b) / s ≤ e / s := by
    have : ∫ b in (0:ℝ)..s, t b = ∑ ω, P ω * |U ω - V ω| := by
      simp only [t]
      rw [intervalIntegral.integral_finsetSum (fun ω _ => (hdiffI_int ω).const_mul (P ω))]
      refine sum_congr rfl fun ω _ => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact integral_diffI hs (hUVs ω)
    rw [this]
    apply div_le_div_of_nonneg_right _ hs.le
    calc ∑ ω, P ω * |U ω - V ω| ≤ ∑ ω, P ω * e :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hUV ω) (hP ω)
      _ = e := by rw [← sum_mul, h1, one_mul]
  have hJ := jensen_interval hs h3_concave continuous_h3.continuousOn ht01 (hti 0 s) (hgti 0 s)
  have havg0 : 0 ≤ (∫ b in (0:ℝ)..s, t b) / s :=
    div_nonneg (intervalIntegral.integral_nonneg hs.le fun b _ => (ht01 b).1) hs.le
  have hmono : h3 ((∫ b in (0:ℝ)..s, t b) / s) ≤ h3 (e / s) :=
    h3_mono havg0 hint_t (by rw [div_le_iff₀ hs]; linarith)
  have hsymm : ∀ b ω, diffI V U s b ω = diffI U V s b ω := fun b ω => by
    unfold diffI; by_cases h : lab U s b ω = lab V s b ω
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hVUs : ∀ ω, |V ω - U ω| ≤ s := fun ω => by rw [abs_sub_comm]; exact hUVs ω
  have one_dir : ∀ (A B : Ω → ℝ), (∀ b, gridEnt P A s b ≤ gridEnt P B s b + h3 (t b)) →
      avgEnt P A s - avgEnt P B s ≤ h3 (e / s) := by
    intro A B hAB
    rw [avgEnt, avgEnt, ← sub_div, ← integral_sub (intervalIntegrable_gridEnt hP h1 s 0 s)
      (intervalIntegrable_gridEnt hP h1 s 0 s)]
    calc (∫ b in (0:ℝ)..s, (gridEnt P A s b - gridEnt P B s b)) / s
        ≤ (∫ b in (0:ℝ)..s, h3 (t b)) / s := by
          apply div_le_div_of_nonneg_right _ hs.le
          exact integral_mono_on hs.le ((intervalIntegrable_gridEnt hP h1 s 0 s).sub
            (intervalIntegrable_gridEnt hP h1 s 0 s)) (hgti 0 s) fun b _ => by
              linarith [hAB b]
      _ ≤ h3 ((∫ b in (0:ℝ)..s, t b) / s) := hJ
      _ ≤ h3 (e / s) := hmono
  have d1 := one_dir U V fun b => gridEnt_diff_le hP h1 hs hUVs b
  have d2 := one_dir V U fun b => by
    have := gridEnt_diff_le (U := V) (V := U) hP h1 hs hVUs b
    simp only [hsymm] at this; exact this
  rw [abs_le]; constructor <;> linarith

end
end Okamoto.Info
