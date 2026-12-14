import Okamoto.Slices
import Okamoto.Box

/-! # A slice of largest dimension exists (Theorem 16)

Records of `Lmax a n · e^{-sn}` give equal-weight samples on one slice whose
prefix masses decay at rate `s`; a limit height carries a slice of dimension
`lrate a / log 3`. -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- A sequence tending to infinity has records beyond any index. -/
lemma exists_record {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) (j : ℕ) :
    ∃ n, j ≤ n ∧ ∀ m ≤ n, g m ≤ g n := by
  set M := ∑ m ∈ Finset.range j, |g m|
  have hM : ∀ m < j, g m ≤ M := fun m hm =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |g m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hm))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hg.eventually_gt_atTop M).and (eventually_ge_atTop j))
  obtain ⟨n, hn, hmax⟩ := (Finset.range (N+1)).exists_max_image g ⟨N, Finset.mem_range.mpr (by omega)⟩
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hgN := hmax N (Finset.mem_range.mpr (by omega))
  refine ⟨n, ?_, fun m hm => hmax m (Finset.mem_range.mpr (by omega))⟩
  by_contra hlt
  push Not at hlt
  linarith [hM n hlt, (hN N le_rfl).1]

variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2)

include ha ha1 hh in
open Classical in
lemma card_prefix_le {n k : ℕ} (hk : k ≤ n) (y : ℝ) (u : Block) :
    ((words n).filter (fun w => y ∈ J a w ∧ w.take k = u)).card ≤ Lmax a (n-k) := by
  refine le_trans (Finset.card_le_card (t := ((words (n-k)).filter
    (fun v => y ∈ J a (u ++ v))).image (fun v => u ++ v)) ?_) (Finset.card_image_le.trans
    (card_ext_le ha hh u (n-k) y))
  intro w hw
  obtain ⟨hw1, hy, hu⟩ := by simpa only [Finset.mem_filter] using hw
  have hn : n = k + (n - k) := by omega
  rw [hn] at hw1
  obtain ⟨_, hv, he⟩ := words_add_split hw1
  rw [hu] at he
  refine Finset.mem_image.mpr ⟨w.drop k, Finset.mem_filter.mpr ⟨hv, ?_⟩, he.symm⟩
  rwa [← he]

lemma H_image_append (u v : Block) : H (u ++ v) '' I ⊆ H u '' I := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨H v t, H_mem v ht, (H_append u v t).symm⟩

open Classical in
lemma card_near_prefixes (k : ℕ) (z r : ℝ) (hr : 2 * r ≤ mesh k) :
    ((words k).filter (fun u => ∃ x ∈ H u '' I, dist x z < r)).card ≤ 2 := by
  apply small_spread _ idx 1
  · intro u hu v hv he
    exact idx_inj (by rw [mem_words.mp (Finset.mem_filter.mp hu).1,
      mem_words.mp (Finset.mem_filter.mp hv).1]) he
  · intro u hu v hv
    obtain ⟨hu1, x, hx, hxz⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv1, x', hx', hxz'⟩ := Finset.mem_filter.mp hv
    have hlu := mem_words.mp hu1
    have hlv := mem_words.mp hv1
    have h1 := H_image_sub u hx
    have h2 := H_image_sub v hx'
    rw [hlu] at h1; rw [hlv] at h2
    rw [Real.dist_eq, abs_lt] at hxz hxz'
    have hm := mesh_pos k
    have : (idx u : ℝ) < idx v + 2 := by
      have h3 : (idx u : ℝ) * mesh k < (idx v + 2) * mesh k := by nlinarith [h1.1, h2.2]
      exact lt_of_mul_lt_mul_right h3 hm.le
    have : idx u < idx v + 2 := by exact_mod_cast this
    omega

include ha ha1 hh in
open Classical in
lemma count_ball_le {n k : ℕ} (hk : k ≤ n) {r : ℝ} (hr : 2 * r ≤ mesh k) (y z : ℝ)
    (xw : Block → ℝ) (hx : ∀ w ∈ words n, y ∈ J a w → xw w ∈ H w '' I) :
    ((words n).filter (fun w => y ∈ J a w ∧ dist (xw w) z < r)).card ≤ 2 * Lmax a (n-k) := by
  set P := (words k).filter (fun u => ∃ x ∈ H u '' I, dist x z < r)
  calc ((words n).filter (fun w => y ∈ J a w ∧ dist (xw w) z < r)).card
      ≤ (P.biUnion (fun u => (words n).filter (fun w => y ∈ J a w ∧ w.take k = u))).card := by
        apply Finset.card_le_card
        intro w hw
        obtain ⟨hw1, hy, hd⟩ := by simpa only [Finset.mem_filter] using hw
        have hn : n = k + (n - k) := by omega
        have hw1' := hw1
        rw [hn] at hw1'
        obtain ⟨hu, _, he⟩ := words_add_split hw1'
        refine Finset.mem_biUnion.mpr ⟨w.take k, Finset.mem_filter.mpr ⟨hu, xw w, ?_, hd⟩,
          Finset.mem_filter.mpr ⟨hw1, hy, rfl⟩⟩
        have := hx w hw1 hy
        have hsub : H w '' I ⊆ H (w.take k) '' I := by
          conv_lhs => rw [he]
          exact H_image_append _ _
        exact hsub this
    _ ≤ ∑ u ∈ P, ((words n).filter (fun w => y ∈ J a w ∧ w.take k = u)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ P, Lmax a (n-k) := Finset.sum_le_sum fun u _ => card_prefix_le ha ha1 hh hk y u
    _ = P.card * Lmax a (n-k) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * Lmax a (n-k) := Nat.mul_le_mul_right _ (card_near_prefixes k z r hr)

include ha ha1 hh in
lemma Lmax_ge_exp (n : ℕ) : exp (lrate a * n) ≤ Lmax a n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp only [Nat.cast_zero, mul_zero, exp_zero]; exact_mod_cast one_le_Lmax 0
  · have h := lrate_le ha ha1 hh h0.ne'
    have hn : (0:ℝ) < n := by exact_mod_cast h0
    rw [le_div_iff₀ hn] at h
    rw [← exp_log (Lmax_pos' (a := a) n)]; exact exp_le_exp.mpr h

include ha ha1 hh in
lemma tendsto_weight {s : ℝ} (hs : s < lrate a) :
    Tendsto (fun m : ℕ => (Lmax a m : ℝ) * exp (-s * m)) atTop atTop := by
  refine tendsto_atTop_mono (fun m => ?_) (tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hs)))
  simp only [Function.comp]
  calc exp ((lrate a - s) * m) = exp (lrate a * m) * exp (-s * m) := by rw [← exp_add]; ring_nf
    _ ≤ Lmax a m * exp (-s*m) :=
        mul_le_mul_of_nonneg_right (Lmax_ge_exp ha ha1 hh m) (exp_pos _).le

lemma isClosed_slice (ha : 0 < a) (ha1 : a < 1) (y : ℝ) : IsClosed (slice a y) := by
  have : slice a y = I ∩ fn a ⁻¹' {y} := by ext x; simp [slice]
  rw [this]
  exact (fn_cont ha ha1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

lemma isCompact_slice (ha : 0 < a) (ha1 : a < 1) (y : ℝ) : IsCompact (slice a y) :=
  isCompact_Icc.of_isClosed_subset (isClosed_slice ha ha1 y) fun _ hx => hx.1

/-- A neighbourhood of a slice contains all points of nearby height. -/
lemma slice_nhds (ha : 0 < a) (ha1 : a < 1) {y : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hKV : slice a y ⊆ V) : ∃ ε > 0, ∀ x ∈ I, |fn a x - y| < ε → x ∈ V := by
  have hK' : IsCompact (I \ V) := isCompact_Icc.diff hV
  rcases (I \ V).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hxV
    have : x ∈ I \ V := ⟨hx, hxV⟩
    rw [he] at this; exact this
  · have hc : ContinuousOn (fun x => |fn a x - y|) (I \ V) :=
      (continuous_abs.comp_continuousOn ((fn_cont ha ha1).sub continuousOn_const)).mono
        diff_subset
    obtain ⟨x0, hx0, hmin⟩ := hK'.exists_isMinOn hne hc
    refine ⟨|fn a x0 - y|, ?_, fun x hx hlt => ?_⟩
    · apply abs_pos.mpr
      intro h0
      exact hx0.2 (hKV ⟨hx0.1, by linarith [sub_eq_zero.mp h0]⟩)
    · by_contra hxV
      have := hmin ⟨hx, hxV⟩
      simp only [mem_setOf_eq] at this
      linarith

lemma exists_pow_scale {r : ℝ} (hr0 : 0 < r) (hr : 2 * r ≤ 1) :
    ∃ k : ℕ, 2 * r ≤ mesh k ∧ mesh k < 6 * r := by
  set k := ⌊log (1/(2*r)) / log 3⌋₊
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hq : 1 ≤ 1/(2*r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hlog : 0 ≤ log (1/(2*r)) / log 3 := div_nonneg (log_nonneg hq) hl3.le
  refine ⟨k, ?_, ?_⟩
  · have h1 := Nat.floor_le hlog
    rw [le_div_iff₀ hl3, ← log_pow] at h1
    have h2 : (3:ℝ)^k ≤ 1/(2*r) := by
      have := exp_le_exp.mpr h1
      rwa [exp_log (by positivity), exp_log (by positivity)] at this
    rw [mesh, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  · have h1 := Nat.lt_floor_add_one (log (1/(2*r)) / log 3)
    rw [div_lt_iff₀ hl3] at h1
    have h2 : 1/(2*r) < (3:ℝ)^(k+1) := by
      have := exp_lt_exp.mpr h1
      rw [exp_log (by positivity)] at this
      rw [← exp_log (show (0:ℝ) < 3^(k+1) by positivity), log_pow]
      push_cast at this ⊢
      linarith
    rw [mesh, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity), pow_succ] at h2
    linarith

include ha ha1 hh in
/-- Theorem 16, attainment: some horizontal slice has dimension `lrate a / log 3`. -/
theorem exists_slice_dim (ha12 : 1/2 < a) :
    ∃ y ∈ I, ENNReal.ofReal (lrate a / log 3) ≤ dimH (slice a y) := by
  classical
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  set ℓ := lrate a with hℓdef
  have hℓ : 0 < ℓ :=
    (log_pos (by linarith : (1:ℝ) < 4*a-1)).trans_le (log_Z_le_lrate ha ha1 hh ha12)
  have hℓ3 : ℓ ≤ log 3 := lrate_le_log3
  set sj : ℕ → ℝ := fun j => ℓ * (1 - 1/((j:ℝ)+2)) with hsjdef
  have hsj_lt : ∀ j, sj j < ℓ := fun j => by
    simp only [hsjdef]; have : 0 < 1/((j:ℝ)+2) := by positivity
    nlinarith
  have hsj_pos : ∀ j, 0 < sj j := fun j => by
    simp only [hsjdef]
    have : 1/((j:ℝ)+2) < 1 := by rw [div_lt_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]
    exact mul_pos hℓ (by linarith)
  have hsj_mono : Monotone sj := by
    intro i j hij
    simp only [hsjdef]
    have : 1/((j:ℝ)+2) ≤ 1/((i:ℝ)+2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
    nlinarith
  have hsj_tend : Tendsto sj atTop (𝓝 ℓ) := by
    have : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h2 := (this.const_sub 1).const_mul ℓ
    simp only [sub_zero, mul_one] at h2
    exact h2
  have hrec : ∀ j, ∃ n, j ≤ n ∧ ∀ m ≤ n,
      (Lmax a m : ℝ) * exp (-(sj j) * m) ≤ Lmax a n * exp (-(sj j) * n) :=
    fun j => exists_record (tendsto_weight ha ha1 hh (hsj_lt j)) j
  choose nj hnj hrecj using hrec
  have hw : ∀ j, ∃ w ∈ words (nj j), mcount a (nj j) (low a w) = Lmax a (nj j) :=
    fun j => exists_Lmax _
  choose wj hwj hmj using hw
  have hyI : ∀ j, low a (wj j) ∈ I := fun j => J_sub ha ha1 _ (low_mem_J a _)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hyI
  refine ⟨y, hy, ?_⟩
  have key : ∀ j0, ENNReal.ofReal (sj j0 / log 3) ≤ dimH (slice a y) := by
    intro j0
    set d := sj j0 / log 3
    have hd : 0 < d := div_pos (hsj_pos j0) hl3
    refine le_dimH_of_samples (isCompact_slice ha ha1 y) hd (C := 12) (by norm_num) ?_
    intro V hV hKV δ hδ
    obtain ⟨ε, hε, hεV⟩ := slice_nhds ha ha1 hV hKV
    have ev1 : ∀ᶠ j in atTop, |low a (wj (φ j)) - y| < ε := by
      have := (Metric.tendsto_nhds.mp hlim) ε hε
      filter_upwards [this] with j hj
      simpa [Real.dist_eq] using hj
    have ev2 : ∀ᶠ j in atTop, mesh (nj (φ j)) ≤ δ := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((mesh_tendsto).eventually (ge_mem_nhds hδ))
      filter_upwards [eventually_ge_atTop M] with j hj
      exact hM _ (hj.trans ((hφ.id_le j).trans (hnj _)))
    have ev3 : ∀ᶠ j in atTop, j0 ≤ φ j := by
      filter_upwards [eventually_ge_atTop j0] with j hj
      exact hj.trans (hφ.id_le j)
    obtain ⟨j, hj1, hj2, hj3⟩ := (ev1.and (ev2.and ev3)).exists
    set n := nj (φ j)
    set yy := low a (wj (φ j))
    set s := sj (φ j)
    set F := (words n).filter (fun w => yy ∈ J a w)
    have hFcard : (F.card : ℝ) = Lmax a n := by
      have := hmj (φ j); exact_mod_cast this
    have hLpos : (0:ℝ) < Lmax a n := Lmax_pos' n
    have hpt : ∀ w : Block, ∃ x : ℝ, yy ∈ J a w → x ∈ H w '' I ∧ x ∈ I ∧ fn a x = yy := by
      intro w
      by_cases hw : yy ∈ J a w
      · have := cylinder_range ha ha1 w
        rw [show Icc (low a w) (low a w + scale a w) = J a w from rfl] at this
        rw [← this] at hw
        obtain ⟨t, ht, hft⟩ := hw
        exact ⟨H w t, fun _ => ⟨⟨t, ht, rfl⟩, H_mem w ht, hft⟩⟩
      · exact ⟨0, fun h => absurd h hw⟩
    choose xw hxw using hpt
    set T := F.image xw
    set wt : ℝ → ℝ := fun x => ((F.filter (fun w => xw w = x)).card : ℝ) / Lmax a n
    have hfib : ∀ T' : Finset ℝ, T' ⊆ T →
        ∑ x ∈ T', ((F.filter (fun w => xw w = x)).card : ℝ) =
          ((F.filter (fun w => xw w ∈ T')).card : ℝ) := by
      intro T' _
      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact_mod_cast Finset.sum_ite_eq T' (xw w) (fun _ => (1:ℕ))
    refine ⟨T, wt, fun x _ => by positivity, ?_, ?_, ?_⟩
    · simp only [wt, ← Finset.sum_div]
      rw [hfib T le_rfl, div_eq_one_iff_eq hLpos.ne', ← hFcard,
        Finset.filter_true_of_mem fun w hw => Finset.mem_image_of_mem xw hw]
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hxI, hfx⟩ := hxw w (Finset.mem_filter.mp hw).2
      exact hεV _ hxI (by rw [hfx]; exact hj1)
    · intro z r hr hr1
      have hr0 : 0 < r := hδ.trans_le hr
      have hsum : ∑ x ∈ T.filter (fun x => dist x z < r), wt x =
          ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) / Lmax a n := by
        simp only [wt, ← Finset.sum_div]
        rw [hfib _ (Finset.filter_subset _ _)]
        congr 3
        apply Finset.filter_congr
        intro w hw
        rw [Finset.mem_filter]
        exact and_iff_right (Finset.mem_image_of_mem xw hw)
      rw [hsum]
      have hdj : d ≤ s / log 3 :=
        div_le_div_of_nonneg_right (hsj_mono (hj3)) hl3.le
      have hds1 : s / log 3 ≤ 1 := by rw [div_le_one hl3]; linarith [hsj_lt (φ j)]
      by_cases hbig : 1 < 2 * r
      · have hcnt : ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) ≤ Lmax a n := by
          rw [← hFcard]; exact_mod_cast Finset.card_filter_le _ _
        have hd1 : d ≤ 1 := hdj.trans hds1
        have : (1:ℝ)/2 ≤ r^d := by
          calc (1:ℝ)/2 = (1/2)^(1:ℝ) := by norm_num
            _ ≤ (1/2)^d := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hd1
            _ ≤ r^d := rpow_le_rpow (by norm_num) (by linarith) hd.le
        calc _ ≤ (1:ℝ) := by rw [div_le_one hLpos]; exact hcnt
          _ ≤ 12 * r^d := by linarith
      · push Not at hbig
        obtain ⟨k, hk1, hk2⟩ := exists_pow_scale hr0 hbig
        have hkn : k ≤ n := by
          by_contra hlt; push Not at hlt
          have : mesh k ≤ mesh n := by
            unfold mesh
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num) hlt.le)
          linarith [mesh_pos k]
        have hcnt := count_ball_le ha ha1 hh hkn hk1 yy z xw
          (fun w _ hw => (hxw w hw).1)
        rw [show (words n).filter (fun w => yy ∈ J a w ∧ dist (xw w) z < r) =
          F.filter (fun w => dist (xw w) z < r) by rw [Finset.filter_filter]] at hcnt
        have hrecn := hrecj (φ j) (n - k) (Nat.sub_le _ _)
        have hratio : (Lmax a (n-k) : ℝ) / Lmax a n ≤ exp (-s * k) := by
          rw [div_le_iff₀ hLpos]
          have he : exp (-s * (n:ℝ)) = exp (-s * ((n-k : ℕ) : ℝ)) * exp (-s * k) := by
            rw [← exp_add]; congr 1; push_cast [Nat.cast_sub hkn]; ring
          rw [he] at hrecn
          have := exp_pos (-s * ((n-k : ℕ) : ℝ))
          nlinarith [exp_pos (-s * (k:ℝ))]
        have hexp : exp (-s * k) ≤ 6 * r^d := by
          have hm : exp (-s * k) = (mesh k)^(s / log 3) := by
            rw [mesh, one_div, ← rpow_natCast, ← rpow_neg (by norm_num),
              ← rpow_mul (by norm_num), rpow_def_of_pos (by norm_num)]
            congr 1; field_simp
          rw [hm]
          calc (mesh k)^(s / log 3) ≤ (6*r)^(s / log 3) :=
                rpow_le_rpow (mesh_pos k).le hk2.le (div_pos (hsj_pos _) hl3).le
            _ = 6^(s / log 3) * r^(s / log 3) := mul_rpow (by norm_num) hr0.le
            _ ≤ 6^(1:ℝ) * r^d := mul_le_mul
                (rpow_le_rpow_of_exponent_le (by norm_num) hds1)
                (rpow_le_rpow_of_exponent_ge hr0 hr1 hdj) (by positivity) (by positivity)
            _ = 6 * r^d := by norm_num
        calc ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) / Lmax a n
            ≤ (2 * Lmax a (n-k) : ℝ) / Lmax a n := by
              apply div_le_div_of_nonneg_right _ hLpos.le; exact_mod_cast hcnt
          _ = 2 * ((Lmax a (n-k) : ℝ) / Lmax a n) := by ring
          _ ≤ 2 * (6 * r^d) := by nlinarith
          _ = 12 * r^d := by ring
  have ht : Tendsto (fun j => ENNReal.ofReal (sj j / log 3)) atTop
      (𝓝 (ENNReal.ofReal (ℓ / log 3))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hsj_tend.div_const _)
  exact le_of_tendsto' ht key

end
end Okamoto
