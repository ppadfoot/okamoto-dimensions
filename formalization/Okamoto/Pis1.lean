import Okamoto.MeasG1
/-!
# Theorem 11, strict drop: stationarity of the coded law

For an affine system with independent letters, the stationary law `ν` satisfies
`ν(E) = Σ_{|w| = n} P(w) ν(G_w⁻¹ E)` and, for a cost function with positive values, the
analogous identity over the words that first reach a given cost.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The map of a word. -/
def wm (w : List ι) (t : ℝ) : ℝ := S.trn w + S.slp w * t

/-- The probability of a word. -/
def wp (w : List ι) : ℝ := (w.map S.p).prod

lemma continuous_wm (w : List ι) : Continuous (S.wm w) := by unfold wm; fun_prop

lemma wp_nonneg (w : List ι) : 0 ≤ S.wp w := by
  unfold wp; induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, List.prod_cons]; exact mul_nonneg (S.p_nonneg i) ih

lemma wp_pos (w : List ι) : 0 < S.wp w := by
  unfold wp; induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, List.prod_cons]; exact mul_pos (S.p_pos i) ih

lemma wp_cons (i : ι) (w : List ι) : S.wp (i :: w) = S.p i * S.wp w := by simp [wp]

lemma wm_cons (i : ι) (w : List ι) (t : ℝ) : S.wm (i :: w) t = S.u i + S.l i * S.wm w t := by
  simp only [wm, trn, slp]; ring

lemma wm_append (v w : List ι) (t : ℝ) : S.wm (v ++ w) t = S.wm v (S.wm w t) := by
  simp only [wm, S.trn_append, S.slp_append]; ring

lemma nu_compl_Icc : S.nu (Icc 0 1)ᶜ = 0 := by
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), S.nu_Icc, measure_univ, tsub_self]

lemma pre_ofFn {n : ℕ} (v : Fin n → ι) (ω : ℕ → ι) (h : ∀ k : Fin n, ω k = v k) :
    pre ω n = List.ofFn v := by
  simp only [pre]; congr 1; funext k; exact h k

lemma prod_ofReal_p {n : ℕ} (v : Fin n → ι) :
    ∏ k, ENNReal.ofReal (S.p (v k)) = ENNReal.ofReal (S.wp (List.ofFn v)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => S.p_nonneg _]
  congr 1
  simp [wp, List.prod_ofFn]

/-- **Stationarity at length `n`.** -/
theorem nu_words (n : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    S.nu E = ∑ v : Fin n → ι, ENNReal.ofReal (S.wp (List.ofFn v)) *
      S.nu (S.wm (List.ofFn v) ⁻¹' E) := by
  classical
  have hcyl : ∀ v : Fin n → ι, S.seqM {ω | (∀ k : Fin n, ω k = v k) ∧ S.Tout ω ∈ E} =
      ENNReal.ofReal (S.wp (List.ofFn v)) * S.nu (S.wm (List.ofFn v) ⁻¹' E) := by
    intro v
    have hm : MeasurableSet (S.wm (List.ofFn v) ⁻¹' E) := (S.continuous_wm _).measurable hE
    have hset : {ω | (∀ k : Fin n, ω k = v k) ∧ S.Tout ω ∈ E} =
        {ω | (∀ k : Fin n, ω k = v k) ∧ sh n ω ∈ S.Tout ⁻¹' (S.wm (List.ofFn v) ⁻¹' E)} := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [S.Tout_eq ω n, pre_ofFn v ω h1] at h2; exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [S.Tout_eq ω n, pre_ofFn v ω h1]; exact h2
    rw [hset, S.cyl_prod n v (S.measurable_Tout hm), S.prod_ofReal_p, ← S.nu_apply hm]
  rw [S.nu_apply hE]
  have hU : S.Tout ⁻¹' E = ⋃ v ∈ (Finset.univ : Finset (Fin n → ι)),
      {ω | (∀ k : Fin n, ω k = v k) ∧ S.Tout ω ∈ E} := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion₂.mpr ⟨fun k => ω k, Finset.mem_univ _, fun k => rfl, h⟩
    · intro h
      obtain ⟨v, -, hv⟩ := mem_iUnion₂.mp h
      exact hv.2
  rw [hU, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun v _ => hcyl v
  · intro v _ v' _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
    funext k; rw [← h1.1 k, h2.1 k]
  · intro v _
    exact (measurableSet_cyl n v).inter (S.measurable_Tout hE)

lemma pre_eq_iff (w : List ι) (ω : ℕ → ι) :
    pre ω w.length = w ↔ ∀ k : Fin w.length, ω k = w.get k := by
  constructor
  · intro h k
    have h' : List.ofFn (fun k : Fin w.length => ω k) = List.ofFn w.get :=
      h.trans (List.ofFn_get w).symm
    exact congrFun (List.ofFn_injective h') k
  · intro h
    rw [pre_ofFn w.get ω h, List.ofFn_get]

lemma measurableSet_pre_eq (w : List ι) : MeasurableSet {ω : ℕ → ι | pre ω w.length = w} := by
  have : {ω : ℕ → ι | pre ω w.length = w} = {ω | ∀ k : Fin w.length, ω k = w.get k} := by
    ext ω; exact pre_eq_iff w ω
  rw [this]; exact measurableSet_cyl _ _

/-- A word followed by an output event. -/
theorem seqM_word (w : List ι) {E : Set ℝ} (hE : MeasurableSet E) :
    S.seqM {ω | pre ω w.length = w ∧ S.Tout ω ∈ E} =
      ENNReal.ofReal (S.wp w) * S.nu (S.wm w ⁻¹' E) := by
  have hm : MeasurableSet (S.wm w ⁻¹' E) := (S.continuous_wm _).measurable hE
  have hpre := pre_eq_iff (ι := ι) w
  have hset : {ω | pre ω w.length = w ∧ S.Tout ω ∈ E} =
      {ω | (∀ k : Fin w.length, ω k = w.get k) ∧
        sh w.length ω ∈ S.Tout ⁻¹' (S.wm w ⁻¹' E)} := by
    ext ω
    simp only [mem_setOf_eq, mem_preimage]
    rw [hpre]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [S.Tout_eq ω w.length, pre_ofFn w.get ω h1, List.ofFn_get] at h2; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [S.Tout_eq ω w.length, pre_ofFn w.get ω h1, List.ofFn_get]; exact h2
  rw [hset, S.cyl_prod w.length w.get (S.measurable_Tout hm), S.prod_ofReal_p, List.ofFn_get,
    ← S.nu_apply hm]

/-! ### Stopping at a cost -/

section stop

variable (c : ι → ℕ)

/-- The cost of a word. -/
def cost (w : List ι) : ℕ := (w.map c).sum

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma cost_cons (i : ι) (w : List ι) : cost c (i :: w) = c i + cost c w := by simp [cost]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma cost_append (v w : List ι) : cost c (v ++ w) = cost c v + cost c w := by simp [cost]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma cost_take_le (w : List ι) (m : ℕ) : cost c (w.take m) ≤ cost c w := by
  conv_rhs => rw [← List.take_append_drop m w]
  rw [cost_append]; omega

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma length_le_cost (hc : ∀ i, 1 ≤ c i) (w : List ι) : w.length ≤ cost c w := by
  induction w with
  | nil => simp [cost]
  | cons i w ih => rw [cost_cons, List.length_cons]; have := hc i; omega

/-- Words whose cost first reaches `k` at their end. -/
def isStop (k : ℕ) (w : List ι) : Prop := k ≤ cost c w ∧ ∀ m < w.length, cost c (w.take m) < k

omit [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma isStop_length_le (hc : ∀ i, 1 ≤ c i) {k : ℕ} {w : List ι} (hw : isStop c k w) :
    w.length ≤ k := by
  by_contra h; push Not at h
  have h1 := hw.2 k h
  have h2 := length_le_cost c hc (w.take k)
  rw [List.length_take, min_eq_left h.le] at h2
  omega

open Classical in
/-- The finite set of stopping words of cost `k`. -/
def stopSet (k : ℕ) : Finset (List ι) :=
  ((Finset.range (k+1)).biUnion fun m =>
    (Finset.univ : Finset (Fin m → ι)).image List.ofFn).filter (isStop c k)

lemma mem_stopSet (hc : ∀ i, 1 ≤ c i) {k : ℕ} {w : List ι} : w ∈ stopSet c k ↔ isStop c k w := by
  classical
  unfold stopSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (isStop_length_le c hc h)), Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _,
      List.ofFn_get w⟩⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma pre_take (ω : ℕ → ι) {m n : ℕ} (h : m ≤ n) : (pre ω n).take m = pre ω m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.take_left' (length_pre ω m)]

/-- The stopping time. -/
def stopT (hc : ∀ i, 1 ≤ c i) (k : ℕ) (ω : ℕ → ι) : ℕ :=
  Nat.find (⟨k, (length_pre ω k).symm.le.trans (length_le_cost c hc _)⟩ :
    ∃ m, k ≤ cost c (pre ω m))

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma isStop_stopT (hc : ∀ i, 1 ≤ c i) (k : ℕ) (ω : ℕ → ι) :
    isStop c k (pre ω (stopT c hc k ω)) := by
  classical
  refine ⟨Nat.find_spec (⟨k, (length_pre ω k).symm.le.trans (length_le_cost c hc _)⟩ :
    ∃ m, k ≤ cost c (pre ω m)), fun m hm => ?_⟩
  rw [length_pre] at hm
  rw [pre_take ω hm.le]
  unfold stopT at hm
  exact not_le.mp (Nat.find_min (p := fun m => k ≤ cost c (pre ω m)) _ hm)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma stopT_eq (hc : ∀ i, 1 ≤ c i) {k : ℕ} {ω : ℕ → ι} {w : List ι} (hw : isStop c k w)
    (hpre : pre ω w.length = w) : stopT c hc k ω = w.length := by
  classical
  unfold stopT
  rw [Nat.find_eq_iff]
  refine ⟨by rw [hpre]; exact hw.1, fun m hm => ?_⟩
  rw [← pre_take ω hm.le, hpre]
  exact not_le.mpr (hw.2 m hm)

/-- **Stationarity over the words first reaching a cost.** -/
theorem nu_stop (hc : ∀ i, 1 ≤ c i) (k : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    S.nu E = ∑ w ∈ stopSet c k, ENNReal.ofReal (S.wp w) * S.nu (S.wm w ⁻¹' E) := by
  classical
  rw [S.nu_apply hE]
  have hU : S.Tout ⁻¹' E = ⋃ w ∈ stopSet c k, {ω | pre ω w.length = w ∧ S.Tout ω ∈ E} := by
    ext ω
    constructor
    · intro h
      refine mem_iUnion₂.mpr ⟨pre ω (stopT c hc k ω), (mem_stopSet c hc).mpr
        (isStop_stopT c hc k ω), ?_, h⟩
      rw [length_pre]
    · intro h
      obtain ⟨w, -, hw⟩ := mem_iUnion₂.mp h
      exact hw.2
  rw [hU, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun w _ => S.seqM_word w hE
  · intro w hw w' hw' hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
    have e1 := stopT_eq c hc ((mem_stopSet c hc).mp hw) h1.1
    have e2 := stopT_eq c hc ((mem_stopSet c hc).mp hw') h2.1
    rw [← h1.1, ← h2.1, ← e1, ← e2]
  · intro w _
    exact (measurableSet_pre_eq w).inter (S.measurable_Tout hE)

end stop

end AffSys
end
end Okamoto.Info
