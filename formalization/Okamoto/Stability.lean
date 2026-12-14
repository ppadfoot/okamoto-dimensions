import Okamoto.Limit
namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

variable {a d : ℝ} {S : Finset Block} {n k L : ℕ}

lemma continuous_V (w : Block) (x : ℝ) : Continuous (fun t => V t w x) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    simp only [V,vert]
    fin_cases i <;> norm_num <;> fun_prop

lemma continuous_height (n k : ℕ) : Continuous (fun t => height t n k) := by
  unfold height
  fun_prop
lemma continuous_Y (ha : 1/2<a) (n k : ℕ) : ContinuousAt (fun t => Y t n k) a :=
  ((continuous_height _ _).continuousAt.log (height_pos ha n k).ne').neg
lemma stable_floor (ha : 1/2<a) (n k : ℕ) (w : Block) :
    ∀ᶠ t in 𝓝 a, row a n k w ≤ row t n k w + 1 ∧ row t n k w ≤ row a n k w + 1 := by
  let f (t : ℝ) := low t w/height t n k
  have hc : ContinuousAt f a := ((continuous_V w 0).min (continuous_V w 1)).continuousAt.div
    (continuous_height n k).continuousAt (height_pos ha n k).ne'
  filter_upwards [hc.eventually (ball_mem_nhds _ zero_lt_one)] with t ht
  change dist (f t) (f a) < 1 at ht
  rw [Real.dist_eq,abs_lt] at ht
  have h (x y : ℝ) (hxy : x < y+1) : ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 := by
    rcases le_total x 0 with he|he
    · simp [Nat.floor_of_nonpos he]
    have hb : (⌊x⌋₊:ℝ) < (⌊y⌋₊:ℝ)+1+1 := by
      linarith [Nat.floor_le he,Nat.lt_floor_add_one y]
    exact Nat.le_of_lt_succ (by exact_mod_cast hb)
  exact ⟨h (f a) (f t) (by linarith),h (f t) (f a) (by linarith)⟩

lemma Family.stable (h : Family a n k S L) (ha : 1/2<a) :
    ∀ᶠ t in 𝓝 a, Family t n k S (3*L) := by
  have hf := S.eventually_all.mpr (fun w _ => stable_floor ha n k w)
  filter_upwards [hf] with t ht
  refine ⟨h.sub,Nat.mul_pos (by decide) h.pos,h.size,?_⟩
  intro j
  let J := Finset.Icc (j-1) (j+1)
  let A (i : ℕ) := S.filter (fun w => row a n k w=i)
  have he : S.filter (fun w => row t n k w=j) ⊆ J.biUnion A := by
    intro w hw
    obtain ⟨hw1,hw2⟩ := Finset.mem_filter.mp hw
    have hh := ht w hw1
    exact Finset.mem_biUnion.mpr ⟨row a n k w,Finset.mem_Icc.mpr (by omega),
      Finset.mem_filter.mpr ⟨hw1,rfl⟩⟩
  apply (Finset.card_le_card he).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_card_nsmul J _ (2*L) (fun i _ => h.bound i)).trans
  have hj : J.card ≤ 3 := by unfold J; rw [Nat.card_Icc]; omega
  simp only [smul_eq_mul]
  nlinarith

lemma robust_exponent (ha : 1/2<a) (ha1 : a<1) (hn : 0<n) (hk : k≤n) (L T : ℕ) (hl : 0<L) :
    exponent a n k T L ≤ exponent a n k T (3*L) + err a n := by
  have hp := neg_pos.mpr (log_neg (by linarith : 0<a) ha1)
  have he : log 3 / Y a n k ≤ err a n := by
    unfold err
    apply (div_le_div_of_nonneg_left (log_pos (by norm_num : (1:ℝ)<3)).le
      (by positivity : 0 < (n:ℝ)* -log a) (Y_ge ha ha1 hk)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have he' : log 3 / X n ≥ 0 := div_nonneg (log_pos (by norm_num)).le (X_pos hn).le
  unfold exponent
  push_cast
  rw [show (10:ℝ)*(3*L)=3*(10*L) by ring,Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity)]
  simp only [div_eq_mul_inv] at he he' ⊢
  linarith

lemma exists_robust (ha : 1/2<a) (ha1 : a<1) (hd : 1≤d) (hd' : d < hdim a) :
    ∃ n k S L, 0<n ∧ k≤n ∧ Y a n k<X n ∧ Family a n k S L ∧ d < exponent a n k S.card (3*L) := by
  let ε := (hdim a-d)/3
  have he : 0<ε := by unfold ε; linarith
  have ht : Tendsto (D a) atTop (𝓝 (hdim a)) := dimension_limit ha ha1
  obtain ⟨n,⟨hn,hs⟩,ht'⟩ := (((eventually_gt_atTop 0).and (err_small ha ha1 he)).and
    (ht.eventually (lt_mem_nhds (show d+2*ε<hdim a by unfold ε;linarith)))).exists
  change d+2*ε < D a n at ht'
  by_contra! h
  have hc : D a n ≤ (d+ε) + err a n := by
    apply D_bound ha ha1 hn (by linarith)
    intro k hk hy S L hS
    exact (robust_exponent ha ha1 hn hk L S.card hS.pos).trans
      (add_le_add (h n k S L hn hk hy hS) hs.le)
  linarith

lemma hdim_eq_one (ha : 0<a) (hb : a≤1/2) : hdim a = 1 := by
  rw [hdim,graph_dim_one ha hb,ENNReal.toReal_one]
lemma hdim_one_all (ha : 0<a) (hb : a<1) : 1 ≤ hdim a := by
  rcases le_or_gt a (1/2) with h|h
  · exact (hdim_eq_one ha h).ge
  exact hdim_ge h hb

theorem hdim_lsc (ha : 0<a) (ha1 : a<1) : LowerSemicontinuousAt hdim a := by
  intro d hd
  by_cases hd' : d<1
  · filter_upwards [lt_mem_nhds ha,gt_mem_nhds ha1] with t ht ht'
    exact hd'.trans_le (hdim_one_all ht ht')
  have ha' : 1/2<a := by
    by_contra! hh
    rw [hdim_eq_one ha hh] at hd
    exact hd' hd
  obtain ⟨n,k,S,L,hn,hk,hy,hS,he⟩ := exists_robust ha' ha1 (le_of_not_gt hd') hd
  have hc : ContinuousAt (fun t => exponent t n k S.card (3*L)) a :=
    (continuousAt_const.div (continuous_Y ha' n k) (Y_pos ha' ha1 hn hk).ne').add continuousAt_const
  filter_upwards [hS.stable ha',hc.eventually (lt_mem_nhds he),lt_mem_nhds ha',gt_mem_nhds ha1,
    (continuous_Y ha' n k).eventually (gt_mem_nhds hy)] with t hs ht ht0 ht1 hy'
  exact lt_of_lt_of_le ht ((ENNReal.ofReal_le_iff_le_toReal (dim_finite ht0 ht1)).mp
    (hs.dim_le ht0 ht1 hk hn hy'))

theorem dimension_lower_semicontinuous : LowerSemicontinuousOn hdim (Ioo 0 1) :=
  fun _ ha y hy => (hdim_lsc ha.1 ha.2 y hy).filter_mono nhdsWithin_le_nhds

end
end Okamoto
