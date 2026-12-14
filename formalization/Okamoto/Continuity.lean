import Okamoto.Stability
namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology
variable {a : ℝ}

def fullBox (a : ℝ) := boxD (max (1/2) a)
lemma fullBox_low (h : a ≤ 1/2) : fullBox a = 1 := by
  rw [fullBox,max_eq_left h,boxD]
  norm_num
lemma fullBox_high (h : 1/2 < a) : fullBox a = boxD a := by
  rw [fullBox,max_eq_right h.le]

lemma mono_cover (ha : 0<a) (hh : a≤1/2) {r : ℝ} (hr : 0<r) :
    Covers a r (⌊2/r⌋₊+1) := by
  have ha1 : a<1 := by linarith
  let f (x : ℝ) := x + fn a x
  have hc : ContinuousOn f I := continuousOn_id.add (fn_cont ha ha1)
  have he : Icc (0:ℝ) 2 ⊆ f '' I := by
    simpa [f,fn_zero ha ha1,fn_one ha ha1,one_add_one_eq_two] using
      intermediate_value_Icc zero_le_one hc
  have hz (i : Fin (⌊2/r⌋₊+1)) : ∃ t ∈ I, f t = i.val*r := by
    apply he
    have hu := Nat.le_of_lt_succ i.isLt
    exact ⟨by positivity, (le_div_iff₀ hr).mp ((Nat.cast_le.mpr hu).trans
      (Nat.floor_le (by positivity)))⟩
  choose t ht hq using hz
  refine ⟨fun i => (t i,fn a (t i)),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hy := fn_mem ha ha1 hx
  obtain ⟨i,hl,hu⟩ := grid_cell hr (show f x ∈ Icc 0 (0+2) from
    ⟨add_nonneg hx.1 hy.1,by unfold f;linarith [hx.2,hy.2]⟩)
  simp only [zero_add,← hq i,f] at hl hu
  have hm := fn_mono ha hh
  have h : t i ≤ x := by
    by_contra! h'
    linarith [hm hx (ht i) h'.le]
  have hv := hm (ht i) hx h
  exact mem_iUnion.mpr ⟨i,⟨h,by dsimp only;linarith⟩,⟨hv,by dsimp only;linarith⟩⟩

lemma cover_projection {r : ℝ} (hr : 0<r) {m : ℕ} (h : Covers a r m) : 1 ≤ (m:ℝ)*r := by
  obtain ⟨p,hp⟩ := h
  have hs : Icc (0:ℝ) (0+1) ⊆ ⋃ j ∈ Finset.univ, Icc (p j).1 ((p j).1+r) := by
    intro x hx
    rw [zero_add] at hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hp ⟨x,hx,rfl⟩)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,hj.1⟩
  simpa using interval_cost _ (fun j => (p j).1) hr.le hs

lemma mono_box (ha : 0<a) (hh : a≤1/2) :
    Tendsto (fun r : ℝ => log (countSquares a r) / -log r) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun r => -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hu := ((tendsto_const_nhds (x:=log 3)).div_atTop ht).const_add 1
  rw [add_zero] at hu
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), 1 ≤ log (countSquares a r) / -log r ∧
      log (countSquares a r) / -log r ≤ 1 + log 3 / -log r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with r hr hr'
    change 0<r at hr
    change r<1 at hr'
    obtain ⟨hc,hn⟩ := count_min (mono_cover ha hh hr)
    have h1 := cover_projection hr hc
    have hpos : (0:ℝ)<countSquares a r := pos_of_mul_pos_left (zero_lt_one.trans_le h1) hr.le
    have h2 : (countSquares a r:ℝ) * r ≤ 3 := by
      have hh' : (countSquares a r:ℝ) ≤ (⌊2/r⌋₊:ℝ)+1 := by exact_mod_cast hn
      have hm : (countSquares a r:ℝ)-1 ≤ 2/r :=
        (sub_le_iff_le_add.mpr hh').trans (Nat.floor_le (by positivity))
      linarith [(le_div_iff₀ hr).mp hm]
    have h3 := log_nonneg h1
    have h4 := log_le_log (by positivity) h2
    rw [log_mul hpos.ne' hr.ne'] at h3 h4
    have h5 := neg_pos.mpr (log_neg hr hr')
    rw [le_div_iff₀ h5,div_le_iff₀ h5,add_mul,div_mul_cancel₀ _ h5.ne']
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (he.mono fun _ hr => hr.1) (he.mono fun _ hr => hr.2)

theorem all_box (ha : 0<a) (ha1 : a<1) :
    Tendsto (fun r : ℝ => log (countSquares a r) / -log r) (𝓝[>] 0) (𝓝 (fullBox a)) := by
  rcases le_or_gt a (1/2) with h|h
  · rw [fullBox_low h];exact mono_box ha h
  · rw [fullBox_high h];exact box_dimension h ha1

theorem hdim_le_box (ha : 0<a) (ha1 : a<1) : hdim a ≤ fullBox a := by
  rcases le_or_gt a (1/2) with h|h
  · rw [hdim_eq_one ha h,fullBox_low h]
  rw [fullBox_high h,hdim]
  simpa only [ENNReal.toReal_ofReal (boxD_pos h).le] using
    (ENNReal.toReal_le_toReal (dim_finite h ha1) ENNReal.ofReal_ne_top).mpr (graph_dim_upper h ha1)

theorem fullBox_continuous : Continuous fullBox := by
  have h : Continuous (fun t : ℝ => log (4*max (1/2) t-1)) := by
    apply Continuous.log (by fun_prop)
    intro t
    change 4*max (1/2) t-1 ≠ 0
    linarith [le_max_left (1/2:ℝ) t]
  exact continuous_const.add (h.div_const _)

theorem continuous_at_equality (ha : 0<a) (ha1 : a<1) (he : hdim a = fullBox a) :
    ContinuousAt hdim a := by
  apply tendsto_order.mpr
  refine ⟨hdim_lsc ha ha1,?_⟩
  intro b hb
  rw [he] at hb
  filter_upwards [lt_mem_nhds ha,gt_mem_nhds ha1,
    fullBox_continuous.continuousAt.eventually (gt_mem_nhds hb)] with t ht ht1 h
  exact lt_of_le_of_lt (hdim_le_box ht ht1) h

theorem discontinuity_implies_drop (ha : 0<a) (ha1 : a<1) (h : ¬ ContinuousAt hdim a) :
    hdim a < fullBox a :=
  lt_of_le_of_ne (hdim_le_box ha ha1) (fun he => h (continuous_at_equality ha ha1 he))
end
end Okamoto
