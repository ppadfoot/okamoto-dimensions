import Okamoto.Natural3
import Okamoto.Growth6
import Okamoto.Ranges
/-!
# Positivity of the exact-map entropy rate, and the threshold of Corollary 14

Two words `u ≠ v` of length `L` whose maps have disjoint images of `[0,1]` give a gain of
entropy at every block: the exact map of `u`-or-`v` followed by any word, together with the
information whether the first block is `u` or `v` (and otherwise the block itself),
determines the first block and the exact map of the rest. Hence
`h(L+m) ≥ h(m) + P(u) log((P(u)+P(v))/P(u)) + P(v) log((P(u)+P(v))/P(v))`, and the rate
`h_0` is positive. For uniform digits take `u = 0^L`, `v = 2^L` with `a^L < 1/2`.

Consequently, for `1/2 < a < 1`, `d_G(a) > 1` exactly when `a²(2a-1) > 1/27`, and the
interval graph dimension exceeds `d_G` when `a²(2a-1) ≤ 1/27`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

namespace Info.AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- Merge the two words `u, v` into one value. -/
def mergeUV {L : ℕ} (u v : Fin L → ι) (b : Fin L → ι) : Option (Fin L → ι) :=
  if b = u ∨ b = v then none else some b

omit [Nonempty ι] in
lemma mass_id_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Ω → ℝ) (ω : Ω) :
    mass P id ω = P ω := by
  unfold mass; simp [Finset.filter_eq']

omit [Nonempty ι] in
lemma mass_merge_out {L : ℕ} (P : (Fin L → ι) → ℝ) {u v b : Fin L → ι} (hb : ¬(b = u ∨ b = v)) :
    mass P (mergeUV u v) (mergeUV u v b) = P b := by
  unfold mass
  have : Finset.univ.filter (fun ω => mergeUV u v ω = mergeUV u v b) = {b} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mergeUV,
      if_neg hb]
    split_ifs with h
    · simp only [reduceCtorEq, false_iff]; rintro rfl; exact hb h
    · simp
  rw [this, Finset.sum_singleton]

omit [Nonempty ι] in
lemma mass_merge_in {L : ℕ} (P : (Fin L → ι) → ℝ) {u v b : Fin L → ι} (huv : u ≠ v)
    (hb : b = u ∨ b = v) :
    mass P (mergeUV u v) (mergeUV u v b) = P u + P v := by
  unfold mass
  have : Finset.univ.filter (fun ω => mergeUV u v ω = mergeUV u v b) = {u, v} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mergeUV, if_pos hb]
    split_ifs with h
    · simp [h]
    · simp only [reduceCtorEq, false_iff]; exact h
  rw [this, Finset.sum_pair huv]

/-- The information lost by merging `u` and `v`. -/
def gainUV {L : ℕ} (u v : Fin L → ι) : ℝ :=
  ent (iidP S.p L) id - ent (iidP S.p L) (mergeUV u v)

lemma iidP_pos' (L : ℕ) (b : Fin L → ι) : 0 < iidP S.p L b :=
  Finset.prod_pos fun i _ => S.p_pos _

lemma gainUV_pos {L : ℕ} {u v : Fin L → ι} (huv : u ≠ v) : 0 < S.gainUV u v := by
  unfold gainUV
  rw [ent_eq, ent_eq, ← Finset.sum_sub_distrib]
  set P := iidP S.p L
  have hterm : ∀ b, P b * -log (mass P id (id b)) - P b * -log (mass P (mergeUV u v) (mergeUV u v b)) =
      if b = u ∨ b = v then P b * log ((P u + P v) / P b) else 0 := by
    intro b
    rw [id, mass_id_eq]
    split_ifs with h
    · rw [mass_merge_in P huv h, log_div (add_pos (S.iidP_pos' L u) (S.iidP_pos' L v)).ne'
        (S.iidP_pos' L b).ne']
      ring
    · rw [mass_merge_out P h]; ring
  rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfil : Finset.univ.filter (fun b => b = u ∨ b = v) = {u, v} := by
    ext b; simp
  rw [hfil, Finset.sum_pair huv]
  have hu := S.iidP_pos' L u
  have hv := S.iidP_pos' L v
  have h1 : 0 < log ((P u + P v) / P u) := log_pos (by rw [one_lt_div hu]; linarith)
  have h2 : 0 < log ((P u + P v) / P v) := log_pos (by rw [one_lt_div hv]; linarith)
  positivity

/-- **One block of entropy gain.** -/
theorem hS_step {L : ℕ} {u v : Fin L → ι} (huv : u ≠ v)
    (hsep : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1,
      S.trn (List.ofFn u) + S.slp (List.ofFn u) * t ≠ S.trn (List.ofFn v) + S.slp (List.ofFn v) * t')
    (m : ℕ) : S.hS m + S.gainUV u v ≤ S.hS (L + m) := by
  unfold gainUV
  set PP := prodW (iidP S.p L) (iidP S.p m)
  set E := fun q : (Fin L → ι) × (Fin m → ι) => S.emapS (L + m) (appendEquiv L m ι q)
  have hE : ∀ q, E q = mcomp (S.emapS L q.1) (S.emapS m q.2) := fun q => S.emapS_append L m q
  have hhS : S.hS (L + m) = ent PP E := by
    unfold hS; rw [ent_iid_append]
  have hG : ent PP (fun q => (q.1, S.emapS m q.2)) = ent (iidP S.p L) id + S.hS m :=
    ent_prodW_pair (iidP_nonneg S.p_nonneg L) (iidP_nonneg S.p_nonneg m) (iidP_sum S.p_sum L)
      (iidP_sum S.p_sum m) id (S.emapS m)
  have hF : ent PP (pr E fun q => mergeUV u v q.1) ≤ ent PP E + ent PP (fun q => mergeUV u v q.1) :=
    ent_pr_le (prodW_nonneg (iidP_nonneg S.p_nonneg L) (iidP_nonneg S.p_nonneg m))
      (by rw [sum_prodW, iidP_sum S.p_sum, iidP_sum S.p_sum, one_mul])
  have hφ : ent PP (fun q => mergeUV u v q.1) = ent (iidP S.p L) (mergeUV u v) :=
    ent_prodW_fst (iidP_sum S.p_sum m) _
  have hFG : ent PP (pr E fun q => mergeUV u v q.1) = ent PP (fun q => (q.1, S.emapS m q.2)) := by
    refine ent_congr fun q q' => ?_
    simp only [pr, Prod.mk.injEq, hE]
    constructor
    · rintro ⟨hEq, hM⟩
      have h1 : q.1 = q'.1 := by
        by_cases hq : q.1 = u ∨ q.1 = v
        · have hq' : q'.1 = u ∨ q'.1 = v := by
            by_contra hq'
            simp only [mergeUV, if_pos hq, if_neg hq'] at hM
            exact absurd hM (by simp)
          have h2 := congrArg Prod.snd hEq
          simp only [mcomp, AffSys.emapS] at h2
          have t1 := S.trn_mem (List.ofFn q.2)
          have t2 := S.trn_mem (List.ofFn q'.2)
          rcases hq with e1 | e1 <;> rcases hq' with e2 | e2
          · rw [e1, e2]
          · rw [e1, e2] at h2; exact absurd h2 (hsep _ t1 _ t2)
          · rw [e1, e2] at h2; exact absurd h2.symm (hsep _ t2 _ t1)
          · rw [e1, e2]
        · have hq' : ¬(q'.1 = u ∨ q'.1 = v) := by
            intro hq'
            simp only [mergeUV, if_pos hq', if_neg hq] at hM
            exact absurd hM (by simp)
          simp only [mergeUV, if_neg hq, if_neg hq', Option.some.injEq] at hM
          exact hM
      refine ⟨h1, ?_⟩
      rw [h1] at hEq
      have hs : S.slp (List.ofFn q'.1) ≠ 0 := S.slp_ne _
      simp only [mcomp, AffSys.emapS, Prod.mk.injEq] at hEq ⊢
      obtain ⟨e1, e2⟩ := hEq
      exact ⟨mul_left_cancel₀ hs e1, mul_left_cancel₀ hs (add_left_cancel e2)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
  rw [hhS]
  linarith

/-- Linear growth along multiples of the block length. -/
theorem hS_mul_ge {L : ℕ} {u v : Fin L → ι} (huv : u ≠ v)
    (hsep : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1,
      S.trn (List.ofFn u) + S.slp (List.ofFn u) * t ≠ S.trn (List.ofFn v) + S.slp (List.ofFn v) * t')
    (k : ℕ) : k * S.gainUV u v ≤ S.hS (k * L) := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact S.hS_nonneg _
  | succ k ih =>
    have := S.hS_step huv hsep (k * L)
    rw [show (k + 1) * L = L + k * L by ring]
    push_cast; linarith

/-- **The exact-map entropy rate is positive.** -/
theorem hrate_pos {L : ℕ} (hL : 1 ≤ L) {u v : Fin L → ι} (huv : u ≠ v)
    (hsep : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1,
      S.trn (List.ofFn u) + S.slp (List.ofFn u) * t ≠ S.trn (List.ofFn v) + S.slp (List.ofFn v) * t') :
    0 < S.hrate := by
  have hc := S.gainUV_pos huv
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have ht : Tendsto (fun k : ℕ => S.hS (k * L) / ((k * L : ℕ) : ℝ)) atTop (𝓝 S.hrate) :=
    S.tendsto_hS.comp (tendsto_id.atTop_mul_const' (by omega) |>.comp tendsto_id)
  have hge : ∀ᶠ k : ℕ in atTop, S.gainUV u v / L ≤ S.hS (k * L) / ((k * L : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    push_cast
    rw [div_le_div_iff₀ hL' (by positivity)]
    have := S.hS_mul_ge huv hsep k
    nlinarith
  exact lt_of_lt_of_le (div_pos hc hL') (ge_of_tendsto ht hge)

end Info.AffSys

/-! ### Uniform digits -/

variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2)

/-- The letter of a digit. -/
def dlet (d : Digit) : BAlph dunifP := ⟨fun _ => d, mem_bsupp_dunif _⟩

lemma V_const_zero (L : ℕ) (t : ℝ) :
    V a (bflat (List.ofFn fun _ : Fin L => dlet 0)) t = a ^ L * t := by
  induction L with
  | zero => simp [bflat, V]
  | succ L ih =>
    rw [List.ofFn_succ, bflat_cons, V_append, ih]
    simp [dlet, V, vert, pow_succ]; ring

lemma V_const_two (L : ℕ) (t : ℝ) :
    V a (bflat (List.ofFn fun _ : Fin L => dlet 2)) t = 1 - a ^ L + a ^ L * t := by
  induction L with
  | zero => simp [bflat, V]
  | succ L ih =>
    rw [List.ofFn_succ, bflat_cons, V_append, ih]
    have : (2 : Digit) ≠ 0 := by decide
    have h1 : (2 : Digit) ≠ 1 := by decide
    simp [dlet, V, vert, this, h1, pow_succ]; ring

include ha0 ha1 hh in
/-- **`h_0 > 0`** for every `0 < a < 1`, `a ≠ 1/2`. -/
theorem h0_pos : 0 < h0 ha0 ha1 hh := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, a ^ L < 1/2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).eventually (gt_mem_nhds (by norm_num))
      |>.exists
  set L' := L + 1
  have hL' : a ^ L' < 1/2 := lt_of_le_of_lt (pow_le_pow_of_le_one ha0.le ha1.le (by omega)) hL
  set u : Fin L' → BAlph dunifP := fun _ => dlet 0
  set v : Fin L' → BAlph dunifP := fun _ => dlet 2
  have huv : u ≠ v := by
    intro h
    have := congrArg (fun f => (f 0).1 0) h
    simp [u, v, dlet] at this
  unfold h0
  refine (usys ha0 ha1 hh).hrate_pos (L := L') (by omega) huv ?_
  intro t ht t' ht'
  rw [trn_vsys, slp_vsys, trn_vsys, slp_vsys, ← V_affine, ← V_affine, V_const_zero, V_const_two]
  have hp : 0 ≤ a ^ L' := by positivity
  nlinarith [ht.1, ht.2, ht'.1, ht'.2]

/-- Uniqueness of the exact dimension. -/
lemma exactDim_unique {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (hμ : μ ≠ 0) {d d' : ℝ} (h : ExactDim μ d) (h' : ExactDim μ d') : d = d' := by
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨z, hz, hz'⟩ := (h.and h').exists
  exact tendsto_nhds_unique hz hz'

include ha0 ha1 in
lemma dGmeas_ne_zero : dGmeas a ≠ 0 := by
  unfold dGmeas
  intro h
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) h
  simp only [Measure.coe_zero, Pi.zero_apply] at this
  have hm : AEMeasurable (fun x : ℝ => (x, fn a x)) (volume.restrict (Icc (0:ℝ) 1)) :=
    (continuousOn_id.prodMk (fn_cont ha0 ha1)).aemeasurable measurableSet_Icc
  rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ] at this
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at this
  exact one_ne_zero this

lemma Y0_lt_log3_iff (ha12 : 1/2 < a) : Y0 a < log 3 ↔ 1/27 < a ^ 2 * (2 * a - 1) := by
  unfold Y0
  have h2 : 0 < 2 * a - 1 := by linarith
  have hpos : 0 < a ^ 2 * (2 * a - 1) := by positivity
  rw [show |1 - 2 * a| = 2 * a - 1 by rw [abs_of_neg (by linarith)]; ring]
  have e : log ((1:ℝ) / 27) = -(3 * log 3) := by
    rw [show (1:ℝ) / 27 = (3 ^ 3)⁻¹ by norm_num, log_inv, log_pow]; push_cast; ring
  constructor
  · intro h
    have : log (1/27) < log (a ^ 2 * (2 * a - 1)) := by rw [e]; linarith
    exact (log_lt_log_iff (by norm_num) hpos).mp this
  · intro h
    have := log_lt_log (by norm_num) h
    rw [e] at this; linarith

/-- **Corollary 14, threshold.** For `1/2 < a < 1`, `d_G(a) > 1` exactly when
`a²(2a-1) > 1/27`. -/
theorem natural_threshold (ha12 : 1/2 < a) (ha1 : a < 1) {d : ℝ} (hd : ExactDim (dGmeas a) d) :
    1 < d ↔ 1/27 < a ^ 2 * (2 * a - 1) := by
  have ha0 : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  have hdG := (natural_dims ha0 ha1 hh).2
  have he := exactDim_unique (dGmeas_ne_zero ha0 ha1) hd hdG
  have hY := Y0_pos ha0 ha1 hh
  have h0p := h0_pos ha0 ha1 hh
  have hmin : 0 < min 1 (h0 ha0 ha1 hh / Y0 a) := lt_min one_pos (div_pos h0p hY)
  have hL := log_pos (by norm_num : (1:ℝ) < 3)
  rw [he, ← Y0_lt_log3_iff ha12]
  constructor
  · intro h
    have : 0 < max 0 (1 - Y0 a / log 3) := by
      by_contra hc; push_neg at hc
      have : max 0 (1 - Y0 a / log 3) * min 1 (h0 ha0 ha1 hh / Y0 a) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hmin.le
      linarith
    rcases le_total 0 (1 - Y0 a / log 3) with hc | hc
    · rw [max_eq_right hc] at this
      rw [sub_pos, div_lt_one hL] at this; exact this
    · rw [max_eq_left hc] at this; exact absurd this (lt_irrefl 0)
  · intro h
    have : 0 < 1 - Y0 a / log 3 := by rw [sub_pos, div_lt_one hL]; exact h
    rw [max_eq_right this.le]
    nlinarith

/-- **Theorem 19, in particular.** For `1/2 < a < 1` with `a²(2a-1) ≤ 1/27`, the graph over
every nondegenerate interval has Hausdorff dimension larger than `d_G(a)`. -/
theorem growth_natural (ha12 : 1/2 < a) (ha1 : a < 1) (hthr : a ^ 2 * (2 * a - 1) ≤ 1/27)
    {d : ℝ} (hd : ExactDim (dGmeas a) d) {c e : ℝ} (hce : c < e) {J : Set ℝ}
    (hJ1 : Icc c e ⊆ J) (hJ2 : J ⊆ I) : ENNReal.ofReal d < dimH (Gs a J) := by
  have ha0 : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  have hdG := (natural_dims ha0 ha1 hh).2
  have he := exactDim_unique (dGmeas_ne_zero ha0 ha1) hd hdG
  have hd1 : d = 1 := by
    have hnot : ¬ 1 < d := fun h => absurd ((natural_threshold ha12 ha1 hd).mp h) (not_lt.mpr hthr)
    have hY := Y0_pos ha0 ha1 hh
    have hge : 1 ≤ d := by
      rw [he]
      have : 0 ≤ min 1 (h0 ha0 ha1 hh / Y0 a) :=
        le_min zero_le_one (div_nonneg (h0_pos ha0 ha1 hh).le hY.le)
      nlinarith [le_max_left 0 (1 - Y0 a / log 3)]
    linarith [not_lt.mp hnot]
  rw [hd1, ENNReal.ofReal_one, dimH_Gs ha0 ha1 hce hJ1 hJ2]
  exact Growth.growth ha12 ha1

end
end Okamoto
