import Okamoto.Upper
namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

theorem dimension_upper {a d : ℝ} (ha : 1/2<a) (ha1 : a<1)
    (hb : ∀ᶠ n in atTop, D a n ≤ d) :
    dimH (graph a) ≤ ENNReal.ofReal d := by
  have ht : Tendsto (fun δ : ℝ => d + 2 * δ) (𝓝[>] 0) (𝓝 d) := by
    have hh : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hh.const_mul 2).const_add d
  apply ge_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact dimension_upper_slack ha ha1 hδ hb

theorem golden_drop {g : ℝ} (hg : 0<g) (he : g^2+g=1) :
    dimH (graph g) ≤ ENNReal.ofReal (boxD g - Golden.gap g/2) ∧
    ENNReal.ofReal (boxD g - Golden.gap g/2) < ENNReal.ofReal (boxD g) := by
  have par : Golden.Parameters g (g/(4*g-1)) (1-2*(g/(4*g-1))) := ⟨hg,he,rfl,rfl⟩
  obtain ⟨hp,hb⟩ := Golden.golden_D_gap hg he
  refine ⟨dimension_upper par.half par.lt_one hb,?_⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (boxD_pos par.half)]
  linarith

/-- The strict Hausdorff/box dimension gap, with the box dimension
defined by the smallest square cover for each real side length. -/
theorem golden_exception :
    let g : ℝ := (√5-1)/2
    dimH (graph g) < ENNReal.ofReal (1 + log (4*g-1) / log 3) ∧
    Tendsto (fun r : ℝ => log (countSquares g r) / (-log r))
      (𝓝[>] 0) (𝓝 (1 + log (4*g-1) / log 3)) := by
  let g : ℝ := (√5-1)/2
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hg : 0<g := by unfold g; nlinarith [Real.sqrt_nonneg 5]
  have he : g^2+g=1 := by unfold g; nlinarith
  have par : Golden.Parameters g (g/(4*g-1)) (1-2*(g/(4*g-1))) := ⟨hg,he,rfl,rfl⟩
  obtain ⟨h1,h2⟩ := golden_drop hg he
  exact ⟨h1.trans_lt h2,box_dimension par.half par.lt_one⟩

end
end Okamoto
