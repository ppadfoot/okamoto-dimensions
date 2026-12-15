import Okamoto.Carpet1
/-!
# Theorem 2: codes and the attractor

The coded point of `ω : ℕ → ι` is the limit of the corners of the nested rectangles of its
prefixes.  The attractor `K` is the set of coded points: a compact subset of the unit square,
mapped into itself by every word map.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

variable {ι : Type*} (S : PSys ι)

/-- The first `n` letters of a code. -/
def cw (ω : ℕ → ι) (n : ℕ) : List ι := List.ofFn fun k : Fin n => ω k

/-- Concatenation of a word and a code. -/
def ccatI (w : List ι) (ω : ℕ → ι) : ℕ → ι := fun j =>
  if h : j < w.length then w.get ⟨j, h⟩ else ω (j - w.length)

lemma cw_length (ω : ℕ → ι) (n : ℕ) : (cw ω n).length = n := List.length_ofFn

lemma cw_add (ω : ℕ → ι) (n m : ℕ) : cw ω (n + m) = cw ω n ++ cw (fun j => ω (n + j)) m := by
  refine List.ext_get (by simp [cw]) fun k h1 h2 => ?_
  simp only [cw, List.get_eq_getElem, List.getElem_ofFn, List.getElem_append]
  split_ifs with h
  · simp [cw]
  · simp only [cw, List.getElem_ofFn, List.length_ofFn] at h ⊢
    congr 1; omega

lemma cw_ccatI (w : List ι) (ω : ℕ → ι) (m : ℕ) :
    cw (ccatI w ω) (w.length + m) = w ++ cw ω m := by
  rw [cw_add]
  congr 1
  · refine List.ext_get (by simp [cw]) fun k h1 h2 => ?_
    simp [cw, ccatI, h2]
  · congr 1; funext j; simp [ccatI]

namespace PSys

/-- The corner of the rectangle of a word. -/
def corner (w : List ι) : Plane := (S.wmap w).app (0, 0)

lemma zero_mem_USq : ((0:ℝ), (0:ℝ)) ∈ USq := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩

lemma corner_mem (u v : List ι) : S.corner (u ++ v) ∈ (S.wmap u).rect := by
  rw [corner, app_wmap_append]
  exact app_mem_rect _ (S.app_wmap_mem v zero_mem_USq)

lemma dist_le_of_rect {f : PMap} {p q : Plane} (hp : p ∈ f.rect) (hq : q ∈ f.rect) :
    dist p q ≤ max |f.cx| |f.cy| := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  obtain ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ := hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le_max ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith

variable [Finite ι] [Nonempty ι]

lemma rect_diam_le (w : List ι) {p q : Plane} (hp : p ∈ (S.wmap w).rect)
    (hq : q ∈ (S.wmap w).rect) : dist p q ≤ S.rmax ^ w.length :=
  (dist_le_of_rect hp hq).trans (max_le (S.sides_le w).1 (S.sides_le w).2)

variable [Finite ι] [Nonempty ι]

lemma cauchy_corner (ω : ℕ → ι) : CauchySeq fun n => S.corner (cw ω n) := by
  have hb : Tendsto (fun N : ℕ => 2 * S.rmax ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).const_mul 2
  refine cauchySeq_of_le_tendsto_0 (fun N => 2 * S.rmax ^ N) (fun n m N hn hm => ?_) hb
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := S.corner_mem (cw ω N) (cw (fun j => ω (N + j)) a)
  have h2 := S.corner_mem (cw ω N) (cw (fun j => ω (N + j)) b)
  rw [← cw_add] at h1 h2
  have := S.rect_diam_le (cw ω N) h1 h2
  rw [cw_length] at this
  have h0 := pow_nonneg S.rmax_nonneg N
  linarith

/-- The coded point. -/
def cpt (ω : ℕ → ι) : Plane := limUnder atTop fun n => S.corner (cw ω n)

lemma tendsto_cpt (ω : ℕ → ι) : Tendsto (fun n => S.corner (cw ω n)) atTop (𝓝 (S.cpt ω)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (S.cauchy_corner ω)
  rw [cpt, hx.limUnder_eq]; exact hx

lemma cpt_mem_rect (ω : ℕ → ι) (n : ℕ) : S.cpt ω ∈ (S.wmap (cw ω n)).rect := by
  have hcl : IsClosed (S.wmap (cw ω n)).rect := isClosed_Icc.prod isClosed_Icc
  refine hcl.mem_of_tendsto (S.tendsto_cpt ω) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [cw_add]; exact S.corner_mem _ _

lemma cpt_mem_USq (ω : ℕ → ι) : S.cpt ω ∈ USq := by
  have := S.cpt_mem_rect ω 0
  simpa [cw, rect, xlo, ylo, idm] using this

/-- Points with a common prefix of length `n` are within `ρ^n`. -/
lemma dist_cpt_le {ω ω' : ℕ → ι} {n : ℕ} (h : cw ω n = cw ω' n) :
    dist (S.cpt ω) (S.cpt ω') ≤ S.rmax ^ n := by
  have h1 := S.cpt_mem_rect ω n
  have h2 := S.cpt_mem_rect ω' n
  rw [h] at h1
  have := S.rect_diam_le (cw ω' n) h1 h2
  rwa [cw_length] at this

/-- **Invariance.** -/
lemma cpt_ccatI (w : List ι) (ω : ℕ → ι) : S.cpt (ccatI w ω) = (S.wmap w).app (S.cpt ω) := by
  have hc : Continuous (S.wmap w).app := by
    unfold app inx iny; split_ifs <;> fun_prop
  have h1 : Tendsto (fun m => S.corner (cw (ccatI w ω) (w.length + m))) atTop
      (𝓝 (S.cpt (ccatI w ω))) :=
    (S.tendsto_cpt _).comp (tendsto_atTop_mono (fun m => Nat.le_add_left m _) tendsto_id)
  have h2 : Tendsto (fun m => S.corner (cw (ccatI w ω) (w.length + m))) atTop
      (𝓝 ((S.wmap w).app (S.cpt ω))) := by
    have := (hc.tendsto _).comp (S.tendsto_cpt ω)
    refine this.congr fun m => ?_
    simp only [Function.comp, cw_ccatI, corner, app_wmap_append]
  exact tendsto_nhds_unique h1 h2

/-- The attractor. -/
def K : Set Plane := range S.cpt

lemma K_sub : S.K ⊆ USq := by rintro _ ⟨ω, rfl⟩; exact S.cpt_mem_USq ω

lemma app_mem_K (w : List ι) {p : Plane} (hp : p ∈ S.K) : (S.wmap w).app p ∈ S.K := by
  obtain ⟨ω, rfl⟩ := hp; exact ⟨ccatI w ω, S.cpt_ccatI w ω⟩

lemma K_nonempty : S.K.Nonempty := ⟨_, ⟨fun _ => Classical.arbitrary ι, rfl⟩⟩

/-- Every point of the attractor has an address. -/
lemma mem_K_iff {z : Plane} : z ∈ S.K ↔ ∃ ω, S.cpt ω = z := Iff.rfl

variable [TopologicalSpace ι] [DiscreteTopology ι]

lemma continuous_cpt : Continuous S.cpt := by
  refine continuous_iff_continuousAt.mpr fun ω => ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).eventually
    (gt_mem_nhds hε) |>.exists
  -- the cylinder of `ω` of length `n` is open
  have hU : IsOpen {ω' : ℕ → ι | ∀ k < n, ω' k = ω k} := by
    have : {ω' : ℕ → ι | ∀ k < n, ω' k = ω k} =
        ⋂ k ∈ Finset.range n, (fun p : ℕ → ι => p k) ⁻¹' {ω k} := by
      ext; simp
    rw [this]
    exact isOpen_biInter_finset fun k _ =>
      (isOpen_discrete {ω k}).preimage (continuous_apply k)
  filter_upwards [hU.mem_nhds (fun k _ => rfl)] with ω' hω'
  have hcw : cw ω' n = cw ω n := by
    simp only [cw]; congr 1; funext k; exact hω' k k.2
  exact (S.dist_cpt_le hcw).trans_lt hn

lemma isCompact_K : IsCompact S.K := isCompact_range S.continuous_cpt

end PSys

end Carpet
end
end Okamoto
