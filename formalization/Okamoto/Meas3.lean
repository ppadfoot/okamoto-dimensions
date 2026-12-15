import Okamoto.Meas2
import Okamoto.SplitRate
/-!
# Upper bound for the local exponent of the stationary measure

Two mechanisms give large mass to the ball of radius `e^{-nu}` around the
output read from position `j_n`.  First, by the Borel–Cantelli lemma the output
eventually avoids grid cells of mass below `e^{-n(u+ε)}`.  Second, all sequences
whose next groups of `l` letters have the same exact maps land in the ball, and
the probability of these group maps decays at the entropy rate `h_l / l`.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set ProbabilityTheory Metric
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma nu_Icc : S.nu (Icc 0 1) = 1 := by
  rw [S.nu_apply measurableSet_Icc]
  have : S.Tout ⁻¹' Icc 0 1 = univ := eq_univ_of_forall S.Tout_mem
  rw [this, measure_univ]

/-! ### Cells of a grid -/

/-- The cell of mesh `δ` containing `y`. -/
def cell (δ y : ℝ) : Set ℝ := Ico (δ * ⌊y / δ⌋₊) (δ * (⌊y / δ⌋₊ + 1))

lemma mem_cell {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) : y ∈ cell δ y := by
  constructor
  · rw [mul_comm, ← le_div_iff₀ hδ]; exact Nat.floor_le (div_nonneg hy hδ.le)
  · rw [mul_comm, ← div_lt_iff₀ hδ]; exact Nat.lt_floor_add_one _

lemma cell_sub_ball {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) : cell δ y ⊆ closedBall y δ := by
  intro x hx
  have h := mem_cell hδ hy
  rw [mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hx.1, hx.2, h.1, h.2]

/-- The set of points whose cell has small mass is small. -/
lemma nu_bad_cells {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    S.nu {y | y ∈ Icc (0:ℝ) 1 ∧ S.nu (cell δ y) < ENNReal.ofReal t} ≤
      ENNReal.ofReal ((1 / δ + 1) * t) := by
  classical
  set Z := Finset.range (⌊1 / δ⌋₊ + 1)
  set C : ℕ → Set ℝ := fun z => Ico (δ * z) (δ * (z + 1))
  set Zb := Z.filter fun z => S.nu (C z) < ENNReal.ofReal t
  have hsub : {y | y ∈ Icc (0:ℝ) 1 ∧ S.nu (cell δ y) < ENNReal.ofReal t} ⊆ ⋃ z ∈ Zb, C z := by
    rintro y ⟨hy, hyt⟩
    refine mem_iUnion₂.mpr ⟨⌊y / δ⌋₊, Finset.mem_filter.mpr ⟨?_, hyt⟩, mem_cell hδ hy.1⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right hy.2 hδ.le)))
  calc S.nu _ ≤ S.nu (⋃ z ∈ Zb, C z) := measure_mono hsub
    _ ≤ ∑ z ∈ Zb, S.nu (C z) := measure_biUnion_finset_le _ _
    _ ≤ ∑ z ∈ Zb, ENNReal.ofReal t := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2.le
    _ ≤ ∑ z ∈ Z, ENNReal.ofReal t := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ENNReal.ofReal ((⌊1 / δ⌋₊ + 1) * t) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          show ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((⌊1 / δ⌋₊ : ℝ) + 1) by
            rw [← ENNReal.ofReal_natCast]; push_cast; rfl]
    _ ≤ ENNReal.ofReal ((1 / δ + 1) * t) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ht)
        linarith [Nat.floor_le (show (0:ℝ) ≤ 1 / δ by positivity)]

lemma measurable_cell_mass (δ : ℝ) : Measurable fun y => S.nu (cell δ y) := by
  have : (fun y => S.nu (cell δ y)) = (fun z : ℕ => S.nu (Ico (δ * z) (δ * (z + 1)))) ∘
      (fun y => ⌊y / δ⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.div_const δ))

/-- First upper bound: the output avoids light cells. -/
theorem tail_up1 {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (j : ℕ → ℕ) :
    ∀ᵐ ω ∂S.seqM, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (exp (-(n * (u + ε)))) ≤
      S.nu (closedBall (S.Tout (sh (j n) ω)) (exp (-(n * u)))) := by
  set δ : ℕ → ℝ := fun n => exp (-(n * u))
  set t : ℕ → ℝ := fun n => exp (-(n * (u + ε)))
  set Bad : ℕ → Set ℝ := fun n => {y | y ∈ Icc (0:ℝ) 1 ∧ S.nu (cell (δ n) y) < ENNReal.ofReal (t n)}
  have hBad : ∀ n, MeasurableSet (Bad n) := fun n =>
    measurableSet_Icc.inter (measurableSet_lt (S.measurable_cell_mass _) measurable_const)
  set E : ℕ → Set (ℕ → ι) := fun n => {ω | S.Tout (sh (j n) ω) ∈ Bad n}
  have hE : ∀ n, S.seqM (E n) ≤ ENNReal.ofReal (2 * exp (-(n * ε))) := by
    intro n
    rw [show E n = {ω | S.Tout (sh (j n) ω) ∈ Bad n} from rfl, S.seqM_Tout_sh (j n) (hBad n)]
    refine (S.nu_bad_cells (exp_pos _) (exp_pos _).le).trans (ENNReal.ofReal_le_ofReal ?_)
    show (1 / exp (-(n * u)) + 1) * exp (-(n * (u + ε))) ≤ 2 * exp (-(n * ε))
    have h1 : 1 / exp (-(n * u)) * exp (-(n * (u + ε))) = exp (-(n * ε)) := by
      rw [one_div, ← exp_neg, neg_neg, ← exp_add]; ring_nf
    have h2 : exp (-(n * (u + ε))) ≤ exp (-(n * ε)) :=
      exp_le_exp.mpr (by nlinarith [n.cast_nonneg (α := ℝ)])
    nlinarith
  have hsum : ∑' n, S.seqM (E n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
    · exact ENNReal.ofReal_ne_top
    · have : Summable fun n : ℕ => exp (-(n * ε)) := by
        have h := summable_geometric_of_lt_one (exp_pos (-ε)).le (Real.exp_lt_one_iff.mpr (by linarith))
        refine h.congr fun n => ?_
        rw [← exp_nat_mul]; ring_nf
      exact this.mul_left 2
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  have hT := S.Tout_mem (sh (j n) ω)
  have hnot : ¬ S.nu (cell (δ n) (S.Tout (sh (j n) ω))) < ENNReal.ofReal (t n) := fun h => hn ⟨hT, h⟩
  exact (not_lt.mp hnot).trans (measure_mono (cell_sub_ball (exp_pos _) hT.1))

/-! ### Groups of letters with prescribed exact maps -/

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma pre_win (l q : ℕ) (ω : ℕ → ι) : pre (sh q ω) l = List.ofFn (win l q ω) := rfl

/-- Sequences whose first `K` groups of length `l` have prescribed exact maps. -/
def Mset (l K : ℕ) (g : ℕ → ℝ × ℝ) : Set (ℕ → ι) :=
  {ω | ∀ k < K, S.emapS l (win l (k * l) ω) = g k}

omit [MeasurableSingletonClass ι] in
lemma Mset_succ (l K : ℕ) (g : ℕ → ℝ × ℝ) :
    S.Mset l (K + 1) g = {ω | S.emapS l (win l 0 ω) = g 0 ∧ sh l ω ∈ S.Mset l K (fun k => g (k + 1))} := by
  ext ω
  simp only [Mset, mem_setOf_eq, win_sh]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [show (k + 1) * l = l + k * l by ring] at this
  · rintro ⟨h0, h⟩ k hk
    rcases k with _ | k
    · simpa using h0
    · have := h k (by omega)
      rwa [show l + k * l = (k + 1) * l by ring] at this

lemma measurableSet_Mset (l K : ℕ) (g : ℕ → ℝ × ℝ) : MeasurableSet (S.Mset l K g) := by
  have : S.Mset l K g = ⋂ k ∈ Finset.range K, (fun ω => S.emapS l (win l (k * l) ω)) ⁻¹' {g k} := by
    ext ω; simp [Mset]
  rw [this]
  exact Finset.measurableSet_biInter _ fun k _ =>
    ((measurable_of_finite (S.emapS l)).comp (measurable_win l _)) (measurableSet_singleton _)

/-- Probability of prescribed group maps. -/
theorem seqM_Mset (l K : ℕ) (g : ℕ → ℝ × ℝ) :
    S.seqM (S.Mset l K g) = ∏ k ∈ Finset.range K, ENNReal.ofReal (mass (iidP S.p l) (S.emapS l) (g k)) := by
  classical
  induction K generalizing g with
  | zero => simp [Mset]
  | succ K ih =>
    rw [S.Mset_succ, Finset.prod_range_succ', ← ih]
    set A := S.Mset l K (fun k => g (k + 1))
    have hA := S.measurableSet_Mset l K (fun k => g (k + 1))
    have hsplit : {ω : ℕ → ι | S.emapS l (win l 0 ω) = g 0 ∧ sh l ω ∈ A} =
        ⋃ v ∈ Finset.univ.filter (fun v => S.emapS l v = g 0),
          {ω | (∀ k : Fin l, ω k = v k) ∧ sh l ω ∈ A} := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨win l 0 ω, h1, fun k => by simp [win], h2⟩
      · rintro ⟨v, hv, hk, h2⟩
        refine ⟨?_, h2⟩
        have : win l 0 ω = v := by ext k; simp [win, hk k]
        rw [this, hv]
    rw [hsplit, measure_biUnion_finset]
    · rw [mul_comm, mass, ENNReal.ofReal_sum_of_nonneg fun v _ => iidP_nonneg S.p_nonneg l v,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [S.cyl_prod l v hA, iidP, ENNReal.ofReal_prod_of_nonneg fun k _ => S.p_nonneg _]
    · intro v _ w _ hvw
      simp only [Function.onFun]
      refine Set.disjoint_left.mpr fun ω h1 h2 => hvw ?_
      ext k; rw [← h1.1 k, h2.1 k]
    · intro v _
      exact (measurableSet_cyl l v).inter (measurable_sh l hA)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Matching group maps determine the composed map. -/
lemma Mset_emap {l K : ℕ} {g : ℕ → ℝ × ℝ} {ω ω' : ℕ → ι}
    (h : ∀ k < K, S.emapS l (win l (k * l) ω) = g k) (h' : ∀ k < K, S.emapS l (win l (k * l) ω') = g k) :
    S.slp (pre ω (K * l)) = S.slp (pre ω' (K * l)) ∧ S.trn (pre ω (K * l)) = S.trn (pre ω' (K * l)) := by
  induction K with
  | zero => simp [pre]
  | succ K ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => h k (by omega)) (fun k hk => h' k (by omega))
    have e := h K (by omega)
    have e' := h' K (by omega)
    rw [← e'] at e
    simp only [emapS, Prod.mk.injEq] at e
    rw [← pre_win, ← pre_win] at e
    rw [show (K + 1) * l = K * l + l by ring, pre_add, pre_add, slp_append, slp_append, trn_append,
      trn_append, ih1, ih2, e.1, e.2]
    exact ⟨rfl, rfl⟩

lemma Tout_close_of_emap {l K : ℕ} {g : ℕ → ℝ × ℝ} {ω ω' : ℕ → ι}
    (h : ∀ k < K, S.emapS l (win l (k * l) ω) = g k) (h' : ∀ k < K, S.emapS l (win l (k * l) ω') = g k) :
    |S.Tout ω' - S.Tout ω| ≤ |S.slp (pre ω (K * l))| := by
  obtain ⟨e1, e2⟩ := S.Mset_emap h h'
  rw [S.Tout_eq ω (K * l), S.Tout_eq ω' (K * l), ← e1, ← e2, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul]
  have h1 := S.Tout_mem (sh (K * l) ω)
  have h2 := S.Tout_mem (sh (K * l) ω')
  calc |S.slp (pre ω (K * l))| * |S.Tout (sh (K * l) ω') - S.Tout (sh (K * l) ω)|
      ≤ |S.slp (pre ω (K * l))| * 1 := by
        gcongr; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    _ = _ := mul_one _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma log_slp_pre (l K : ℕ) (ω : ℕ → ι) :
    log (1 / |S.slp (pre ω (K * l))|) =
      ∑ k ∈ Finset.range K, log (1 / |S.slp (List.ofFn (win l (k * l) ω))|) := by
  induction K with
  | zero => simp [pre, slp]
  | succ K ih =>
    have hne : ∀ w : List ι, S.slp w ≠ 0 := S.slp_ne
    rw [show (K + 1) * l = K * l + l by ring, pre_add, slp_append, abs_mul, one_div,
      mul_inv, log_mul (inv_ne_zero (abs_ne_zero.mpr (hne _))) (inv_ne_zero (abs_ne_zero.mpr (hne _))),
      ← one_div, ← one_div, ih, Finset.sum_range_succ, pre_win]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma slp_eq_prod (w : List ι) : S.slp w = (w.map S.l).prod := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [slp, ih]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Mean contraction of a group. -/
lemma mean_log_slp (l : ℕ) :
    ∑ v, iidP S.p l v * log (1 / |S.slp (List.ofFn v)|) = l * S.chi := by
  classical
  set g : ι → ℝ := fun a => log (1 / |S.l a|)
  have hlog : ∀ v : Fin l → ι, log (1 / |S.slp (List.ofFn v)|) = ∑ i, g (v i) := by
    intro v
    rw [slp_eq_prod, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply]
    rw [Finset.abs_prod, one_div, ← Finset.prod_inv_distrib,
      Real.log_prod (fun i _ => inv_ne_zero (abs_ne_zero.mpr (S.l_ne _)))]
    simp [g, one_div]
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin l, ∑ v : Fin l → ι, iidP S.p l v * g (v i) = S.chi := by
    intro i
    set f : Fin l → ι → ℝ := fun k a => if k = i then S.p a * g a else S.p a
    have hpt : ∀ v : Fin l → ι, iidP S.p l v * g (v i) = ∏ k, f k (v k) := by
      intro v
      have : ∀ k, f k (v k) = S.p (v k) * (if k = i then g (v k) else 1) := fun k => by
        simp only [f]; split_ifs <;> ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true, iidP]
    simp_rw [hpt]
    rw [← Fintype.prod_sum]
    have : ∀ k, ∑ a, f k a = if k = i then S.chi else 1 := by
      intro k
      simp only [f]
      split_ifs
      · rfl
      · exact S.p_sum
    simp_rw [this, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [hi]
  simp

lemma tendsto_ceil_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (⌈c * n⌉₊ : ℝ) / n) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ => c + 1 / (n:ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']; exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, one_div, inv_mul_cancel₀ hn'.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Second upper bound: groups of `l` letters with the observed exact maps. -/
theorem tail_up2 {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) {l : ℕ} (hl : 0 < l) {j : ℕ → ℕ} {b : ℝ}
    (hj : ∀ n, 0 < n → (j n : ℝ) ≤ b * n) :
    ∀ᵐ ω ∂S.seqM, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (exp (-(n * ((u + ε) / (l * S.chi) * S.hS l + ε)))) ≤
        S.nu (closedBall (S.Tout (sh (j n) ω)) (exp (-(n * u)))) := by
  classical
  have hχ := S.chi_pos
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  set c := (u + ε) / (l * S.chi)
  have hc : 0 < c := by positivity
  set K : ℕ → ℕ := fun n => ⌈c * n⌉₊
  have hK := tendsto_ceil_div hc.le
  set f1 : (Fin l → ι) → ℝ := fun v => -log (mass (iidP S.p l) (S.emapS l) (S.emapS l v))
  set f2 : (Fin l → ι) → ℝ := fun v => log (1 / |S.slp (List.ofFn v)|)
  have hE1 : ∑ v, iidP S.p l v * f1 v = S.hS l := by
    simp only [f1, hS]; rw [ent_eq]
  have hE2 : ∑ v, iidP S.p l v * f2 v = l * S.chi := S.mean_log_slp l
  have h1 := S.slln_move l hl f1 hj hK
  have h2 := S.slln_move l hl f2 hj hK
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hE1] at hω1
  rw [hE2] at hω2
  have hc2 : c * (l * S.chi) = u + ε := by simp only [c]; field_simp
  rw [hc2] at hω2
  have ev1 := hω1.eventually (gt_mem_nhds (show c * S.hS l < c * S.hS l + ε by linarith))
  have ev2 := hω2.eventually (lt_mem_nhds (show u < u + ε by linarith))
  filter_upwards [ev1, ev2, eventually_gt_atTop 0] with n hn1 hn2 hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hn'] at hn1
  rw [lt_div_iff₀ hn'] at hn2
  set T := S.Tout (sh (j n) ω)
  set g : ℕ → ℝ × ℝ := fun k => S.emapS l (win l (j n + k * l) ω)
  have hmem : ∀ k < K n, S.emapS l (win l (k * l) (sh (j n) ω)) = g k := fun k _ => by
    simp only [g, win_sh]
  -- the slope of the observed groups is small
  have hslp : |S.slp (pre (sh (j n) ω) (K n * l))| ≤ exp (-(n * u)) := by
    have hlog := S.log_slp_pre l (K n) (sh (j n) ω)
    simp only [win_sh] at hlog
    have hpos : 0 < |S.slp (pre (sh (j n) ω) (K n * l))| := abs_pos.mpr (S.slp_ne _)
    have : n * u ≤ log (1 / |S.slp (pre (sh (j n) ω) (K n * l))|) := by
      rw [hlog]; linarith
    rw [one_div, log_inv] at this
    rw [← exp_log hpos]
    exact exp_le_exp.mpr (by linarith)
  have hsub : S.Mset l (K n) g ⊆ S.Tout ⁻¹' closedBall T (exp (-(n * u))) := by
    intro ω' hω'
    rw [mem_preimage, mem_closedBall, Real.dist_eq]
    exact (S.Tout_close_of_emap hmem hω').trans hslp
  have hmass : ∀ k, 0 < mass (iidP S.p l) (S.emapS l) (g k) := fun k =>
    mass_pos (iidP_nonneg S.p_nonneg l) (Finset.prod_pos fun i _ => S.p_pos _)
  calc ENNReal.ofReal (exp (-(n * (c * S.hS l + ε))))
      ≤ ENNReal.ofReal (exp (-∑ k ∈ Finset.range (K n), f1 (win l (j n + k * l) ω))) :=
        ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith))
    _ = ∏ k ∈ Finset.range (K n), ENNReal.ofReal (mass (iidP S.p l) (S.emapS l) (g k)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => (hmass k).le]
        congr 1
        simp only [f1, neg_neg, Finset.sum_neg_distrib]
        rw [exp_sum]
        exact Finset.prod_congr rfl fun k _ => exp_log (hmass k)
    _ = S.seqM (S.Mset l (K n) g) := (S.seqM_Mset l (K n) g).symm
    _ ≤ S.seqM (S.Tout ⁻¹' closedBall T (exp (-(n * u)))) := measure_mono hsub
    _ = S.nu (closedBall T (exp (-(n * u)))) := (S.nu_apply measurableSet_closedBall).symm

/-- Upper bound for the local exponent at the output read from position `j_n`. -/
theorem tail_upper {u : ℝ} (hu : 0 < u) {j : ℕ → ℕ} {b : ℝ}
    (hj : ∀ n, 0 < n → (j n : ℝ) ≤ b * n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂S.seqM, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (exp (-(n * (u * S.Istar / S.chi + δ)))) ≤
        S.nu (closedBall (S.Tout (sh (j n) ω)) (exp (-(n * u)))) := by
  have hχ := S.chi_pos
  rcases le_total S.chi S.hrate with hle | hle
  · have hI : S.Istar = S.chi := by rw [S.Istar_eq_min, min_eq_left hle]
    have := S.tail_up1 hu hδ j
    rw [hI, mul_div_assoc, div_self hχ.ne', mul_one]
    exact this
  · have hI : S.Istar = S.hrate := by rw [S.Istar_eq_min, min_eq_right hle]
    have hr0 : 0 ≤ S.hrate := le_trans (S.Istar_nonneg) (by rw [hI])
    set δ' := δ * S.chi / (3 * u)
    have hδ' : 0 < δ' := by positivity
    obtain ⟨l, hl⟩ := (eventually_atTop.mp ((S.tendsto_hS.eventually
      (gt_mem_nhds (show S.hrate < S.hrate + δ' by linarith))).and (eventually_gt_atTop 0)))
    obtain ⟨hl1, hl0⟩ := hl l le_rfl
    set ε := min (δ / 3) (δ * S.chi / (3 * (S.hrate + δ' + 1)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hl' : (0:ℝ) < l := by exact_mod_cast hl0
    have h := S.tail_up2 hu hε hl0 hj
    filter_upwards [h] with ω hω
    filter_upwards [hω] with n hn
    refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) hn
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hn0)
    rw [hI]
    have e1 : (u + ε) / (l * S.chi) * S.hS l = (u + ε) * (S.hS l / l) / S.chi := by
      field_simp
    rw [e1]
    have e2 : (u + ε) * (S.hS l / l) / S.chi ≤ (u + ε) * (S.hrate + δ') / S.chi := by
      gcongr
    have e3 : (u + ε) * (S.hrate + δ') / S.chi =
        u * S.hrate / S.chi + u * δ' / S.chi + ε * (S.hrate + δ') / S.chi := by ring
    have e4 : u * δ' / S.chi = δ / 3 := by simp only [δ']; field_simp
    have e5 : ε * (S.hrate + δ') / S.chi ≤ δ / 3 := by
      rw [div_le_iff₀ hχ]
      have : ε ≤ δ * S.chi / (3 * (S.hrate + δ' + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have e6 : ε ≤ δ / 3 := min_le_left _ _
    linarith

end AffSys
end
end Okamoto.Info
