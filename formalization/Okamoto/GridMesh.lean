import Okamoto.GridEntropy
import Okamoto.EntropyCond

/-! # Comparing grids of different meshes (Section 3, (3.3))

The basic identity `∫_0^t ⌊(x+b)/t⌋ db = x` shows that a cell of length
`s ≤ t` is cut by a coarse grid for a fraction `s/t` of the shifts. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral

lemma floor_mono_add {t : ℝ} (ht : 0 < t) (x : ℝ) : Monotone fun b : ℝ => (⌊(x + b) / t⌋ : ℝ) :=
  fun b b' h => by
    have : (x + b) / t ≤ (x + b') / t := div_le_div_of_nonneg_right (by linarith) ht.le
    show (⌊(x + b) / t⌋ : ℝ) ≤ ⌊(x + b') / t⌋
    exact_mod_cast Int.floor_mono this

lemma ae_ne_point (c : ℝ) : ∀ᵐ b ∂(volume : Measure ℝ), b ≠ c := by
  have := measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := c))
  filter_upwards [this] with b hb using hb

/-- `∫_0^t ⌊(x+b)/t⌋ db = x`. -/
lemma integral_floor_shift {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ b in (0:ℝ)..t, (⌊(x + b) / t⌋ : ℝ) = x := by
  set n := ⌊x / t⌋
  set r := x - n * t
  have hn1 : (n:ℝ) ≤ x / t := Int.floor_le _
  have hn2 : x / t < n + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ ht).mp hn1; simp only [r]; linarith
  have hrt : r < t := by
    have := (div_lt_iff₀ ht).mp hn2; simp only [r]; linarith
  have hint : ∀ c d : ℝ, IntervalIntegrable (fun b : ℝ => (⌊(x + b) / t⌋ : ℝ)) volume c d :=
    fun c d => (floor_mono_add ht x).intervalIntegrable
  rw [← integral_add_adjacent_intervals (hint 0 (t - r)) (hint (t - r) t)]
  have h1 : ∫ b in (0:ℝ)..(t - r), (⌊(x + b) / t⌋ : ℝ) = ∫ b in (0:ℝ)..(t - r), (n : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_point (t - r)] with b hb hbI
    rw [Set.uIoc_of_le (by linarith)] at hbI
    have hlt : b < t - r := lt_of_le_of_ne hbI.2 hb
    congr 1
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ ht]; simp only [r] at hbI; nlinarith [hbI.1]
    · rw [div_lt_iff₀ ht]; simp only [r] at hlt; linarith
  have h2 : ∫ b in (t - r)..t, (⌊(x + b) / t⌋ : ℝ) = ∫ b in (t - r)..t, ((n:ℝ) + 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun b hbI => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hbI
    have : ⌊(x + b) / t⌋ = n + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ ht]; simp only [r] at hbI; linarith [hbI.1]
      · rw [div_lt_iff₀ ht]; simp only [r] at hbI; linarith [hbI.2]
    rw [this]; push_cast; ring
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul]
  simp only [r]; ring

lemma floor_diff_mem {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℝ) :
    ⌊(y + s) / t⌋ = ⌊y / t⌋ ∨ ⌊(y + s) / t⌋ = ⌊y / t⌋ + 1 := by
  have h1 : y / t ≤ (y + s) / t := div_le_div_of_nonneg_right (by linarith) ht.le
  have h2 : (y + s) / t ≤ y / t + 1 := by
    rw [div_add_one ht.ne', div_le_div_iff_of_pos_right ht]; linarith
  have a1 := Int.floor_mono h1
  have a2 := (Int.floor_mono h2).trans_eq (Int.floor_add_one _)
  omega

/-- A cell of length `s ≤ t` is cut by the coarse grid for exactly the length `s`
of shifts in a period. -/
lemma integral_cut {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) (α : ℝ) :
    ∫ b in (0:ℝ)..t, (if ⌊(α + s + b) / t⌋ = ⌊(α + b) / t⌋ then (0:ℝ) else 1) = s := by
  have : ∀ b : ℝ, (if ⌊(α + s + b) / t⌋ = ⌊(α + b) / t⌋ then (0:ℝ) else 1) =
      (⌊(α + s + b) / t⌋ : ℝ) - ⌊(α + b) / t⌋ := by
    intro b
    rcases floor_diff_mem ht hs hst (α + b) with h | h
    · rw [show α + s + b = α + b + s by ring, h]; simp
    · rw [show α + s + b = α + b + s by ring, h, if_neg (by omega)]; push_cast; ring
  rw [integral_congr (fun b _ => this b), integral_sub (floor_mono_add ht _).intervalIntegrable
    (floor_mono_add ht _).intervalIntegrable, integral_floor_shift ht, integral_floor_shift ht]
  ring

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]

/-- Entropy of labels depending measurably on a parameter. -/
lemma measurable_ent_of (P : Ω → ℝ) {X : ℝ → Ω → β}
    (hX : ∀ ω ω', MeasurableSet {b | X b ω' = X b ω}) : Measurable fun b => ent P (X b) := by
  have : (fun b => ent P (X b)) = fun b => ∑ ω, P ω * -log (∑ ω', if X b ω' = X b ω
      then P ω' else 0) := by
    funext b; rw [ent_eq]; refine sum_congr rfl fun ω _ => ?_; rw [mass, sum_filter]
  rw [this]
  refine Finset.measurable_sum _ fun ω _ => measurable_const.mul ?_
  refine (Real.measurable_log.comp ?_).neg
  exact Finset.measurable_sum _ fun ω' _ =>
    Measurable.ite (hX ω ω') measurable_const measurable_const

lemma intervalIntegrable_ent_of {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    {X : ℝ → Ω → β} (hX : ∀ ω ω', MeasurableSet {b | X b ω' = X b ω}) (c d : ℝ) :
    IntervalIntegrable (fun b => ent P (X b)) volume c d := by
  classical
  have := nonempty_of_sum h1
  refine (intervalIntegrable_const (c := log (Fintype.card Ω))).mono_fun'
    (measurable_ent_of P hX).aestronglyMeasurable (Filter.Eventually.of_forall fun b => ?_)
  show ‖ent P (X b)‖ ≤ log (Fintype.card Ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (ent_nonneg hP h1)]
  refine (ent_le_log_card hP h1 (univ.image (X b)) fun ω _ =>
    mem_image_of_mem _ (mem_univ ω)).trans (log_le_log ?_ ?_)
  · exact_mod_cast (univ.image (X b)).card_pos.mpr (univ_nonempty.image _)
  · exact_mod_cast Finset.card_image_le.trans (by simp)

lemma measurableSet_floor_eq (u u' s : ℝ) :
    MeasurableSet {b : ℝ | ⌊(u' + b) / s⌋ = ⌊(u + b) / s⌋} :=
  measurableSet_eq_fun ((measurable_const.add measurable_id).div_const s).floor
    ((measurable_const.add measurable_id).div_const s).floor

/-- The grid label `⌊(U + b)/s⌋`. -/
def lab (U : Ω → ℝ) (s b : ℝ) (ω : Ω) : ℤ := ⌊(U ω + b) / s⌋

lemma gridEnt_eq_lab (P : Ω → ℝ) (U : Ω → ℝ) (s b : ℝ) : gridEnt P U s b = ent P (lab U s b) := rfl

lemma measurableSet_lab (U : Ω → ℝ) (s : ℝ) (ω ω' : Ω) :
    MeasurableSet {b | lab U s b ω' = lab U s b ω} := measurableSet_floor_eq _ _ _

/-- Indicator that the fine cell `k` (mesh `s`, shift `b`) is cut by the coarse
grid (mesh `t`, shift `b'`). -/
def cutI (s t b b' : ℝ) (k : ℤ) : ℝ :=
  if ⌊(k * s - b + s + b') / t⌋ = ⌊(k * s - b + b') / t⌋ then 0 else 1

lemma cutI_nonneg (s t b b' : ℝ) (k : ℤ) : 0 ≤ cutI s t b b' k := by
  unfold cutI; split_ifs <;> norm_num

lemma cutI_le_one (s t b b' : ℝ) (k : ℤ) : cutI s t b b' k ≤ 1 := by
  unfold cutI; split_ifs <;> norm_num

lemma cutI_eq_sub {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) (b b' : ℝ) (k : ℤ) :
    cutI s t b b' k = (⌊(k * s - b + s + b') / t⌋ : ℝ) - ⌊(k * s - b + b') / t⌋ := by
  unfold cutI
  rcases floor_diff_mem ht hs hst (k * s - b + b') with h | h
  · rw [show k * s - b + s + b' = k * s - b + b' + s by ring, h]; simp
  · rw [show k * s - b + s + b' = k * s - b + b' + s by ring, h, if_neg (by omega)]; push_cast; ring

lemma intervalIntegrable_cutI {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) (b : ℝ) (k : ℤ)
    (c d : ℝ) : IntervalIntegrable (fun b' => cutI s t b b' k) volume c d := by
  have : (fun b' => cutI s t b b' k) = fun b' =>
      (⌊(k * s - b + s + b') / t⌋ : ℝ) - ⌊(k * s - b + b') / t⌋ :=
    funext fun b' => cutI_eq_sub ht hs hst b b' k
  rw [this]
  exact (floor_mono_add ht _).intervalIntegrable.sub (floor_mono_add ht _).intervalIntegrable

lemma integral_cutI {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) (b : ℝ) (k : ℤ) :
    ∫ b' in (0:ℝ)..t, cutI s t b b' k = s := integral_cut ht hs hst (k * s - b)

variable {P : Ω → ℝ} {U : Ω → ℝ}

/-- Given a fine label, the coarse label takes at most two values, and only one
unless the fine cell is cut. -/
lemma ent_coarse_fine_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (b b' : ℝ) :
    ent P (pr (lab U t b') (lab U s b)) ≤
      ent P (lab U s b) + log 2 * ∑ ω, P ω * cutI s t b b' (lab U s b ω) := by
  classical
  have ht : 0 < t := hs.trans_le hst
  set K : ℤ → ℕ := fun k => if ⌊(k * s - b + s + b') / t⌋ = ⌊(k * s - b + b') / t⌋ then 1 else 2
  set S : ℤ → Finset ℤ := fun k => {⌊(k * s - b + b') / t⌋, ⌊(k * s - b + s + b') / t⌋}
  have h := ent_pr_le_add_sum_log (X := lab U t b') (Y := lab U s b) hP h1 K
    (fun k => by simp only [K]; split_ifs <;> norm_num) S
    (fun k => by
      simp only [S, K]
      split_ifs with he
      · rw [he]; simp
      · exact Finset.card_le_two)
    (fun ω _ => by
      set k := lab U s b ω
      have hk1 : (k:ℝ) ≤ (U ω + b) / s := Int.floor_le _
      have hk2 : (U ω + b) / s < k + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ hs] at hk1; rw [div_lt_iff₀ hs] at hk2
      set y := (U ω + b') / t
      have hy0 : (k * s - b + b') / t ≤ y := div_le_div_of_nonneg_right (by linarith) ht.le
      have hy1 : y ≤ (k * s - b + s + b') / t := div_le_div_of_nonneg_right (by linarith) ht.le
      have a1 := Int.floor_mono hy0
      have a2 := Int.floor_mono hy1
      have a3 := floor_diff_mem ht hs.le hst (k * s - b + b')
      rw [show k * s - b + b' + s = k * s - b + s + b' by ring] at a3
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      show ⌊y⌋ = _ ∨ ⌊y⌋ = _
      omega)
  refine h.trans_eq ?_
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  simp only [K, cutI]
  split_ifs <;> simp; ring

/-- Averaged over coarse shifts, the extra information is at most `s log 2`. -/
lemma integral_coarse_fine_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (b : ℝ) :
    ∫ b' in (0:ℝ)..t, (ent P (pr (lab U t b') (lab U s b)) - ent P (lab U s b)) ≤ s * log 2 := by
  have ht : 0 < t := hs.trans_le hst
  have hmeas : ∀ ω ω', MeasurableSet {b' | pr (lab U t b') (lab U s b) ω' =
      pr (lab U t b') (lab U s b) ω} := by
    intro ω ω'
    simp only [pr, Prod.mk.injEq, Set.setOf_and]
    exact (measurableSet_lab U t ω ω').inter (MeasurableSet.const _)
  have hint1 : IntervalIntegrable (fun b' => ent P (pr (lab U t b') (lab U s b)) -
      ent P (lab U s b)) volume 0 t :=
    (intervalIntegrable_ent_of hP h1 hmeas 0 t).sub intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun b' => log 2 * ∑ ω, P ω * cutI s t b b' (lab U s b ω))
      volume 0 t := by
    refine IntervalIntegrable.const_mul ?_ _
    have := IntervalIntegrable.sum (Finset.univ : Finset Ω) fun ω _ =>
      (intervalIntegrable_cutI ht hs.le hst b (lab U s b ω) 0 t).const_mul (P ω)
    have h2 : (fun b' => ∑ ω, P ω * cutI s t b b' (lab U s b ω)) =
        ∑ ω, (fun b' => P ω * cutI s t b b' (lab U s b ω)) := by
      funext b'; simp only [Finset.sum_apply]
    rw [h2]; exact this
  calc ∫ b' in (0:ℝ)..t, (ent P (pr (lab U t b') (lab U s b)) - ent P (lab U s b))
      ≤ ∫ b' in (0:ℝ)..t, log 2 * ∑ ω, P ω * cutI s t b b' (lab U s b ω) :=
        integral_mono_on ht.le hint1 hint2 fun b' _ => by
          linarith [ent_coarse_fine_le (U := U) hP h1 hs hst b b']
    _ = log 2 * ∑ ω, P ω * s := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun ω _ => (intervalIntegrable_cutI ht hs.le hst b _ 0 t).const_mul _)]
        congr 1
        refine sum_congr rfl fun ω _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_cutI ht hs.le hst]
    _ = s * log 2 := by rw [← sum_mul, h1]; ring

end
end Okamoto.Info
