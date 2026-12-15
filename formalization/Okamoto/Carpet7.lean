import Okamoto.Carpet6
/-!
# Theorem 2: homogeneous diagonal systems with separated rows and columns

All maps share one diagonal linear part.  Rectangles in different rows are separated along the
slow coordinate by twice the slow side, and rectangles in one row along the fast coordinate by
twice the fast side.  The uniform Bernoulli measure then satisfies
`μ(B(z,ρ)) ≤ B L ρ^s` with `s = log L / X₁ + log B / X₂`, where `e^{-X₁}` and `e^{-X₂}` are the
fast and slow sides.  By the mass distribution principle every set of positive mass has
Hausdorff dimension at least `s`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

/-! ### Mass distribution -/

theorem dimH_ge_of_ball (μ : Measure Plane) {C t : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (h : ∀ z ρ, 0 < ρ → ρ < 1 → μ (closedBall z ρ) ≤ ENNReal.ofReal (C * ρ ^ t))
    {E : Set Plane} (hE : μ E ≠ 0) : ENNReal.ofReal t ≤ dimH E := by
  set t' : ℝ≥0 := t.toNNReal
  have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht.le
  have hlim : Tendsto (fun ρ : ℝ => ENNReal.ofReal (C * ρ ^ t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => C * ρ ^ t) (𝓝 0) (𝓝 (C * 0 ^ t)) :=
      tendsto_const_nhds.mul ((continuous_id.rpow_const fun _ => Or.inr ht.le).tendsto 0)
    rw [zero_rpow ht.ne', mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal (h1.mono_left nhdsWithin_le_nhds)
  have hle : μ ≤ Measure.mkMetric (fun r : ℝ≥0∞ => ENNReal.ofReal C * r ^ (t' : ℝ)) := by
    refine Measure.le_mkMetric _ μ (ENNReal.ofReal (1/2)) (by norm_num) fun s hs => ?_
    rcases s.eq_empty_or_nonempty with hse | ⟨x, hx⟩
    · rw [hse, measure_empty]; exact zero_le
    have hst : ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
    have hbd : Bornology.IsBounded s := isBounded_iff_ediam_ne_top.mpr hst
    set δ := diam s
    have hδ0 : 0 ≤ δ := diam_nonneg
    have hδ : δ ≤ 1/2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hs
    have hed : ediam s = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hst).symm
    have hsub : s ⊆ closedBall x δ := fun y hy => mem_closedBall.mpr (dist_le_diam_of_mem hbd hy hx)
    rw [hed, ht', ENNReal.ofReal_rpow_of_nonneg hδ0 ht.le, ← ENNReal.ofReal_mul hC]
    rcases hδ0.eq_or_lt with h0 | hpos
    · -- a point
      rw [← h0, zero_rpow ht.ne', mul_zero, ENNReal.ofReal_zero]
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
      refine (measure_mono (hsub.trans (closedBall_subset_closedBall ?_))).trans (h x ρ hρ.1 hρ.2)
      rw [← h0]; exact hρ.1.le
    · exact (measure_mono hsub).trans (h x δ hpos (by linarith))
  set c : ℝ≥0∞ := ENNReal.ofReal C + 1
  have hsmul : (Measure.mkMetric (fun r : ℝ≥0∞ => ENNReal.ofReal C * r ^ (t' : ℝ)) : Measure Plane)
      ≤ c • μH[(t' : ℝ)] := by
    refine Measure.mkMetric_mono_smul (by simp [c]) (by simp [c])
      (Eventually.of_forall fun r => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    gcongr; exact le_self_add
  have hne : μH[(t' : ℝ)] E ≠ 0 := by
    intro hz
    have h1 : μ E ≤ (c • μH[(t' : ℝ)]) E := (hle.trans hsmul) E
    rw [Measure.smul_apply, hz, smul_zero] at h1
    exact hE (nonpos_iff_eq_zero.mp h1)
  have := le_dimH_of_hausdorffMeasure_ne_zero hne
  rwa [ENNReal.ofReal]

/-! ### Coordinates -/

/-- The first coordinate when `b`, the second otherwise. -/
def crd (b : Bool) (p : Plane) : ℝ := if b then p.1 else p.2

/-- The matching diagonal entry. -/
def scl (b : Bool) (g : PMap) : ℝ := if b then g.cx else g.cy

lemma crd_app_sub {g : PMap} (hg : g.sw = false) (b : Bool) (p p' : Plane) :
    crd b (g.app p) - crd b (g.app p') = scl b g * (crd b p - crd b p') := by
  cases b <;> simp [crd, scl, app, inx, iny, hg] <;> ring

lemma abs_crd_le_dist (b : Bool) (p p' : Plane) : |crd b p - crd b p'| ≤ dist p p' := by
  rw [Prod.dist_eq]
  cases b
  · simp only [crd, Bool.false_eq_true, if_false]; rw [← Real.dist_eq]; exact le_max_right _ _
  · simp only [crd, if_true]; rw [← Real.dist_eq]; exact le_max_left _ _

/-! ### Homogeneous diagonal systems -/

variable {B L : ℕ} [NeZero B] [NeZero L]

/-- A homogeneous diagonal system on rows and columns with separated rectangles; `b` selects the
fast (column) coordinate. -/
structure DSys (B L : ℕ) extends PSys (Fin B × Fin L) where
  c : ℝ
  d : ℝ
  sw0 : ∀ v, (F v).sw = false
  cx_eq : ∀ v, (F v).cx = c
  cy_eq : ∀ v, (F v).cy = d
  b : Bool
  row_sep : ∀ v v', v.1 ≠ v'.1 → ∀ p ∈ (F v).rect, ∀ p' ∈ (F v').rect,
    2 * |if b then d else c| ≤ |crd (!b) p - crd (!b) p'|
  col_sep : ∀ v v', v.1 = v'.1 → v ≠ v' → ∀ p ∈ (F v).rect, ∀ p' ∈ (F v').rect,
    2 * |if b then c else d| ≤ |crd b p - crd b p'|

namespace DSys

variable (T : DSys B L)

/-- Fast and slow sides. -/
def a1 : ℝ := |if T.b then T.c else T.d|
def a2 : ℝ := |if T.b then T.d else T.c|

lemma wmap_diag (u : List (Fin B × Fin L)) : (T.wmap u).sw = false ∧
    (T.wmap u).cx = T.c ^ u.length ∧ (T.wmap u).cy = T.d ^ u.length := by
  induction u with
  | nil => simp [idm]
  | cons v u ih =>
    simp only [PSys.wmap_cons, comp, T.sw0 v, ih.1, ih.2.1, ih.2.2, T.cx_eq v, T.cy_eq v,
      Bool.xor_false, if_false, Bool.false_eq_true, List.length_cons, pow_succ, true_and]
    constructor <;> ring

lemma rect_snoc (u : List (Fin B × Fin L)) (v : Fin B × Fin L) :
    (T.wmap (u ++ [v])).rect = (T.wmap u).app '' (T.F v).rect := by
  rw [← image_USq, ← image_USq, image_image]
  refine image_congr fun p _ => ?_
  rw [PSys.app_wmap_append]
  simp [app_comp, app_idm]

lemma a1_pos : 0 < T.a1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Fin B × Fin L))
  unfold a1; have h1 := T.cx_pos v; have h2 := T.cy_pos v
  rw [T.cx_eq] at h1; rw [T.cy_eq] at h2; split_ifs <;> assumption

lemma a2_pos : 0 < T.a2 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Fin B × Fin L))
  unfold a2; have h1 := T.cx_pos v; have h2 := T.cy_pos v
  rw [T.cx_eq] at h1; rw [T.cy_eq] at h2; split_ifs <;> assumption

lemma a1_lt : T.a1 < 1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Fin B × Fin L))
  unfold a1; have h1 := T.cx_lt v; have h2 := T.cy_lt v
  rw [T.cx_eq] at h1; rw [T.cy_eq] at h2; split_ifs <;> assumption

lemma a2_lt : T.a2 < 1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Fin B × Fin L))
  unfold a2; have h1 := T.cx_lt v; have h2 := T.cy_lt v
  rw [T.cx_eq] at h1; rw [T.cy_eq] at h2; split_ifs <;> assumption

/-- **Gaps after a common prefix.** -/
lemma gap_list (u : List (Fin B × Fin L)) {v v' : Fin B × Fin L} (hne : v ≠ v') {p p' : Plane}
    (hp : p ∈ (T.wmap (u ++ [v])).rect) (hp' : p' ∈ (T.wmap (u ++ [v'])).rect) :
    (v.1 ≠ v'.1 → 2 * T.a2 ^ (u.length+1) ≤ |crd (!T.b) p - crd (!T.b) p'|) ∧
    (v.1 = v'.1 → 2 * T.a1 ^ (u.length+1) ≤ |crd T.b p - crd T.b p'|) := by
  rw [T.rect_snoc] at hp hp'
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hp'
  obtain ⟨hsw, hcx, hcy⟩ := T.wmap_diag u
  have key : ∀ b', |crd b' ((T.wmap u).app q) - crd b' ((T.wmap u).app q')| =
      |scl b' (T.wmap u)| * |crd b' q - crd b' q'| := by
    intro b'; rw [crd_app_sub hsw, abs_mul]
  constructor
  · intro hr
    have hsep := T.row_sep _ _ hr q hq q' hq'
    have hscl : |scl (!T.b) (T.wmap u)| = T.a2 ^ u.length := by
      unfold scl a2; cases T.b <;> simp [hcx, hcy, abs_pow]
    have ha2 : |if T.b then T.d else T.c| = T.a2 := rfl
    rw [ha2] at hsep
    rw [key, hscl]
    calc 2 * T.a2 ^ (u.length+1) = T.a2 ^ u.length * (2 * T.a2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsep (pow_nonneg T.a2_pos.le _)
  · intro hr
    have hsep := T.col_sep _ _ hr hne q hq q' hq'
    have hscl : |scl T.b (T.wmap u)| = T.a1 ^ u.length := by
      unfold scl a1; cases T.b <;> simp [hcx, hcy, abs_pow]
    have ha1 : |if T.b then T.c else T.d| = T.a1 := rfl
    rw [ha1] at hsep
    rw [key, hscl]
    calc 2 * T.a1 ^ (u.length+1) = T.a1 ^ u.length * (2 * T.a1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsep (pow_nonneg T.a1_pos.le _)

/-- **Gaps at the first difference.** -/
lemma gap {ω ω' : ℕ → Fin B × Fin L} {q : ℕ} (hpre : ∀ k < q, ω k = ω' k) (hne : ω q ≠ ω' q) :
    ((ω q).1 ≠ (ω' q).1 → 2 * T.a2 ^ (q+1) ≤ dist (T.cpt ω) (T.cpt ω')) ∧
    ((ω q).1 = (ω' q).1 → 2 * T.a1 ^ (q+1) ≤ dist (T.cpt ω) (T.cpt ω')) := by
  have hcw : cw ω q = cw ω' q := by simp only [cw]; congr 1; funext k; exact hpre k k.2
  have hs : ∀ η : ℕ → Fin B × Fin L, cw η (q+1) = cw η q ++ [η q] := by
    intro η; rw [cw_add]; simp [cw]
  have h1 := T.cpt_mem_rect ω (q+1)
  have h2 := T.cpt_mem_rect ω' (q+1)
  rw [hs] at h1
  rw [hs, ← hcw] at h2
  have g := T.gap_list (cw ω q) hne h1 h2
  rw [cw_length] at g
  exact ⟨fun hr => (g.1 hr).trans (abs_crd_le_dist _ _ _),
    fun hr => (g.2 hr).trans (abs_crd_le_dist _ _ _)⟩

/-- The uniform Bernoulli measure of the system. -/
def mu : Measure Plane := (bern B L).map T.cpt

lemma measurable_cpt : Measurable T.cpt := T.continuous_cpt.measurable

lemma ball_count (z : Plane) {ρ : ℝ} {k₁ k₂ : ℕ} (h1 : ρ < T.a1 ^ k₁) (h2 : ρ < T.a2 ^ k₂) :
    T.mu (closedBall z ρ) ≤ ((L ^ k₁ * B ^ k₂ : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [mu, Measure.map_apply T.measurable_cpt measurableSet_closedBall]
  refine bern_le _ k₁ k₂ fun ω hω ω' hω' q hpre hne => ?_
  have hd : dist (T.cpt ω) (T.cpt ω') ≤ 2 * ρ := by
    have := dist_triangle_right (T.cpt ω) (T.cpt ω') z
    have h1 := mem_closedBall.mp hω; have h2 := mem_closedBall.mp hω'
    linarith
  obtain ⟨g1, g2⟩ := T.gap hpre hne
  constructor
  · intro hr
    have h := (g1 hr).trans hd
    have : T.a2 ^ (q+1) < T.a2 ^ k₂ := by linarith
    have := (pow_lt_pow_iff_right_of_lt_one₀ T.a2_pos T.a2_lt).mp this
    omega
  · intro hr
    have h := (g2 hr).trans hd
    have : T.a1 ^ (q+1) < T.a1 ^ k₁ := by linarith
    have := (pow_lt_pow_iff_right_of_lt_one₀ T.a1_pos T.a1_lt).mp this
    omega

end DSys

/-! ### From counts to powers -/

lemma exists_depth {a ρ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ k : ℕ, ρ < a ^ k ∧ a ^ (k+1) ≤ ρ := by
  classical
  have hex : ∃ n : ℕ, a ^ n ≤ ρ := (exists_pow_lt_of_lt_one hρ0 ha1).imp fun _ h => h.le
  set N := Nat.find hex
  have hN : a ^ N ≤ ρ := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hN; linarith
  refine ⟨N - 1, ?_, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0)]⟩
  have := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hN0) one_pos)
  exact not_le.mp this

lemma inv_pow_le_rpow {a ρ : ℝ} {M k : ℕ} (hM : 1 ≤ M) (ha0 : 0 < a) (ha1 : a < 1) (hρ0 : 0 < ρ)
    (hk : a ^ (k+1) ≤ ρ) : ((M:ℝ) ^ k)⁻¹ ≤ M * ρ ^ (log M / (-log a)) := by
  have hX : 0 < -log a := neg_pos.mpr (log_neg ha0 ha1)
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hlogM : 0 ≤ log M := log_nonneg (by exact_mod_cast hM)
  have hlog : ((k:ℝ)+1) * log a ≤ log ρ := by
    have := log_le_log (pow_pos ha0 _) hk
    rwa [log_pow, Nat.cast_add, Nat.cast_one] at this
  have h1 : -(((k:ℝ)+1) * log M) ≤ log ρ * (log M / (-log a)) := by
    rw [mul_div_assoc', le_div_iff₀ hX]
    nlinarith
  have h2 : ((M:ℝ) ^ (k+1))⁻¹ ≤ ρ ^ (log M / (-log a)) := by
    rw [rpow_def_of_pos hρ0, ← rpow_natCast, rpow_def_of_pos hM0, ← exp_neg]
    exact exp_le_exp.mpr (by push_cast; linarith)
  calc ((M:ℝ) ^ k)⁻¹ = M * ((M:ℝ) ^ (k+1))⁻¹ := by
        rw [pow_succ, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hM0.ne', mul_one]
    _ ≤ M * ρ ^ (log M / (-log a)) := mul_le_mul_of_nonneg_left h2 hM0.le

namespace DSys

variable (T : DSys B L)

/-- The dimension exponent of the system. -/
def sdim : ℝ := log L / (-log T.a1) + log B / (-log T.a2)

lemma ball_le (z : Plane) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    T.mu (closedBall z ρ) ≤ ENNReal.ofReal ((L * B : ℝ) * ρ ^ T.sdim) := by
  obtain ⟨k₁, hk1, hk1'⟩ := exists_depth T.a1_pos T.a1_lt hρ0 hρ1
  obtain ⟨k₂, hk2, hk2'⟩ := exists_depth T.a2_pos T.a2_lt hρ0 hρ1
  refine (T.ball_count z hk1 hk2).trans ?_
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hB : 1 ≤ B := Nat.pos_of_ne_zero (NeZero.ne B)
  have e1 := inv_pow_le_rpow hL T.a1_pos T.a1_lt hρ0 hk1'
  have e2 := inv_pow_le_rpow hB T.a2_pos T.a2_lt hρ0 hk2'
  have hpos : (0:ℝ) < (L ^ k₁ * B ^ k₂ : ℕ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [mul_inv, sdim, rpow_add hρ0]
  calc ((L:ℝ) ^ k₁)⁻¹ * ((B:ℝ) ^ k₂)⁻¹
      ≤ (L * ρ ^ (log L / (-log T.a1))) * (B * ρ ^ (log B / (-log T.a2))) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

/-- **Lower Hausdorff dimension of the uniform Bernoulli measure.** -/
theorem dimH_ge {E : Set Plane} (hE : T.mu E ≠ 0) : ENNReal.ofReal T.sdim ≤ dimH E := by
  by_cases hs : 0 < T.sdim
  · exact dimH_ge_of_ball T.mu hs (by positivity) (fun z ρ h0 h1 => T.ball_le z h0 h1) hE
  · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hs)]; exact zero_le

lemma mu_K : T.mu T.K = 1 := by
  rw [mu, Measure.map_apply T.measurable_cpt T.isCompact_K.isClosed.measurableSet]
  have : T.cpt ⁻¹' T.K = univ := eq_univ_of_forall fun ω => ⟨ω, rfl⟩
  rw [this, measure_univ]

theorem dimH_K : ENNReal.ofReal T.sdim ≤ dimH T.K := T.dimH_ge (by rw [T.mu_K]; exact one_ne_zero)

end DSys

/-- A system whose maps preserve the attractor of another has its attractor inside it. -/
lemma PSys.K_sub_of_maps {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    (S : PSys ι) (T : PSys κ) (hcl : IsClosed S.K) (h : ∀ v, ∀ p ∈ S.K, (T.F v).app p ∈ S.K) :
    T.K ⊆ S.K := by
  rintro _ ⟨ω, rfl⟩
  obtain ⟨p0, hp0⟩ := S.K_nonempty
  have hmem : ∀ u : List κ, (T.wmap u).app p0 ∈ S.K := by
    intro u; induction u with
    | nil => simpa [app_idm] using hp0
    | cons v u ih => rw [PSys.wmap_cons, app_comp]; exact h v _ ih
  refine hcl.mem_of_tendsto (f := fun n => (T.wmap (cw ω n)).app p0) (b := atTop) ?_
    (Eventually.of_forall fun n => hmem _)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one T.rmax_nonneg T.rmax_lt_one)
  have h1 := (T.wmap (cw ω n)).app_mem_rect (S.K_sub hp0)
  have h2 := T.cpt_mem_rect ω n
  have := T.rect_diam_le (cw ω n) h1 h2
  rwa [cw_length] at this

end Carpet
end
end Okamoto
