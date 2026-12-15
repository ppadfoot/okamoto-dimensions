import Okamoto.BoxR1
import Okamoto.Range8
/-!
# Theorem 20: compact pieces of small upper box dimension

For an exact dimensional finite measure of dimension `d`, a uniform choice of thresholds in
the full-mass argument of Theorem 18 retains a compact piece of positive mass whose upper box
dimension is at most `d` (so that all three dimensions of the piece equal `d`).  Applied to
* length, pulled back simultaneously from the two natural laws: the strengthened set `K`;
* the block laws of Theorem 18: graph pieces of every dimension in `(0, D)`;
* the Cantor laws: height sets of every dimension in `(0,1)`.

Box dimensions of height sets are measured on the horizontal axis: `ubox1 S = ubox (emb '' S)`
with `emb y = (y, 0)`, which counts closed intervals of length `r` covering `S`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal NNReal

section Generic
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

lemma heavySet_mono (μ : Measure X) (t : ℝ) {m m' : ℕ} (h : m ≤ m') :
    heavySet μ t m ⊆ heavySet μ t m' :=
  fun _ hz k hk => hz k (h.trans hk)

/-- **Uniform thresholds.** Up to mass `ε`, the heavy-point thresholds can be chosen uniformly
for all exponents `d + 1/(i+1)`. -/
theorem heavy_good {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ} (h : ExactDim μ d)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ H : Set X, MeasurableSet H ∧ μ Hᶜ ≤ ε ∧
      ∀ i : ℕ, ∃ m, H ⊆ heavySet μ (d + 1/(i+1)) m := by
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  have hm : ∀ i : ℕ, ∃ m, μ (heavySet μ (d + 1/(i+1)) m)ᶜ ≤ ε' i := by
    intro i
    set A := fun m => heavySet μ (d + 1/((i:ℝ)+1)) m
    have hanti : Antitone fun m => (A m)ᶜ := fun m m' hmm =>
      compl_subset_compl.mpr (heavySet_mono μ _ hmm)
    have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun m => (A m)ᶜ)
      (fun m => (measurableSet_heavySet μ _ m).compl.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h0 : μ (⋂ m, (A m)ᶜ) = 0 := by
      have := ae_heavy h (t := d + 1/((i:ℝ)+1))
        (by have : (0:ℝ) < 1/((i:ℝ)+1) := by positivity
            linarith)
      rw [ae_iff] at this
      refine measure_mono_null ?_ this
      intro z hz
      simp only [mem_iInter, mem_compl_iff] at hz
      simp only [mem_setOf_eq, not_exists]
      exact hz
    rw [h0] at hlim
    exact (hlim.eventually (ge_mem_nhds (by exact_mod_cast hε'0 i))).exists
  choose m hm using hm
  refine ⟨⋂ i : ℕ, heavySet μ (d + 1/((i:ℝ)+1)) (m i), .iInter fun i => measurableSet_heavySet μ _ _,
    ?_, fun i => ⟨m i, iInter_subset _ i⟩⟩
  rw [compl_iInter]
  calc μ (⋃ i : ℕ, (heavySet μ (d + 1/((i:ℝ)+1)) (m i))ᶜ)
      ≤ ∑' i : ℕ, μ (heavySet μ (d + 1/((i:ℝ)+1)) (m i))ᶜ := measure_iUnion_le _
    _ ≤ ∑' i : ℕ, (ε' i : ℝ≥0∞) := ENNReal.tsum_le_tsum hm
    _ ≤ ε := hε'.le

/-- Covering a heavy set (through a `1`-Lipschitz map to the plane) at dyadic scales. -/
lemma heavy_cover (μ : Measure X) [IsFiniteMeasure μ] {t : ℝ} {m : ℕ} {S : Set X}
    (hS : S ⊆ heavySet μ t m) {φ : X → Plane} (hφ : LipschitzWith 1 φ) {k : ℕ} (hk : m ≤ k) :
    (coverNum (φ '' S) (4 * (1/2:ℝ)^k) : ℝ) ≤ μ.real univ * (((1/2:ℝ)^k)^t)⁻¹ := by
  classical
  set ρ := (1/2:ℝ)^k
  have hρ : 0 < ρ := by positivity
  have hc : 0 < ρ^t := rpow_pos_of_pos hρ t
  obtain ⟨F, -, hFc, hFcov⟩ := exists_max_separated μ (S := S) (r := 2 * ρ) (by positivity) hc
    (fun z hz => by rw [show 2 * ρ / 2 = ρ by ring]; exact hS hz k hk)
  set T := F.image (fun x => ((φ x).1 - 2*ρ, (φ x).2 - 2*ρ))
  have hcov : φ '' S ⊆ ⋃ p ∈ T, square p.1 p.2 (4 * ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hd⟩ := hFcov z hz
    have hd' : dist (φ z) (φ x) ≤ 2 * ρ := (hφ.dist_le_mul z x).trans (by simpa using hd)
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hd'
    refine mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hx, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [hd'.1.1]
    · linarith [hd'.1.2]
    · linarith [hd'.2.1]
    · linarith [hd'.2.2]
  have h1 := coverNum_le T hcov
  have h2 : (T.card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_image_le
  calc (coverNum (φ '' S) (4*ρ) : ℝ) ≤ F.card := (Nat.cast_le.mpr h1).trans h2
    _ ≤ μ.real univ * (ρ^t)⁻¹ := by rw [le_mul_inv_iff₀ hc]; exact hFc

/-- **Upper box dimension of uniformly heavy sets.** -/
theorem ubox_le_of_heavy (μ : Measure X) [IsFiniteMeasure μ] {d : ℝ} (hd : 0 ≤ d) {S : Set X}
    (hS : ∀ i : ℕ, ∃ m, S ⊆ heavySet μ (d + 1/(i+1)) m) {φ : X → Plane} (hφ : LipschitzWith 1 φ)
    (hU : φ '' S ⊆ USq) : ubox (φ '' S) ≤ ENNReal.ofReal d := by
  have key : ∀ i : ℕ, ubox (φ '' S) ≤ ENNReal.ofReal (d + 1/(i+1)) := by
    intro i
    obtain ⟨m, hm⟩ := hS i
    set t := d + 1/((i:ℝ)+1)
    have ht : 0 ≤ t := by positivity
    refine ubox_le_of_bound (C := μ.real univ * 8^t) ht ?_
    have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 4 * (1/2:ℝ)^m :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    have hm1 : (1/2:ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := r/4) (y := 1/2) (by positivity)
      (by linarith) (by norm_num) (by norm_num)
    have hkm : m ≤ k + 1 := by
      by_contra hcon
      push Not at hcon
      have : (1/2:ℝ)^m ≤ (1/2)^(k+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon.le
      linarith
    have hc := heavy_cover μ hm hφ hkm
    have hmono : coverNum (φ '' S) r ≤ coverNum (φ '' S) (4 * (1/2:ℝ)^(k+1)) :=
      coverNum_anti (by linarith) (usq_cov hU (by positivity))
    have hρ : r / 8 ≤ (1/2:ℝ)^(k+1) := by rw [pow_succ]; linarith
    have hinv : (((1/2:ℝ)^(k+1))^t)⁻¹ ≤ 8^t * r^(-t) := by
      calc (((1/2:ℝ)^(k+1))^t)⁻¹ ≤ ((r/8)^t)⁻¹ :=
            inv_anti₀ (rpow_pos_of_pos (by positivity) t)
              (rpow_le_rpow (by positivity) hρ ht)
        _ = 8^t * r^(-t) := by
            rw [div_rpow hr0.le (by norm_num), rpow_neg hr0.le]; field_simp
    have hμ : 0 ≤ μ.real univ := measureReal_nonneg
    calc (coverNum (φ '' S) r : ℝ) ≤ coverNum (φ '' S) (4*(1/2:ℝ)^(k+1)) := by
          exact_mod_cast hmono
      _ ≤ μ.real univ * (((1/2:ℝ)^(k+1))^t)⁻¹ := hc
      _ ≤ μ.real univ * (8^t * r^(-t)) := mul_le_mul_of_nonneg_left hinv hμ
      _ = μ.real univ * 8^t * r^(-t) := by ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show (0:ℝ) < ε from hε)
  calc ubox (φ '' S) ≤ ENNReal.ofReal (d + 1/(i+1)) := key i
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal (1/(i+1)) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal d + ε := by
        gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hi.le

/-- **A compact positive-mass piece, uniformly heavy, of dimension at least `d`.** -/
theorem exists_heavy_piece {μ : Measure X} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {d : ℝ} (h : ExactDim μ d) {F : Set X} (hF : MeasurableSet F) (hμF : 0 < μ F) :
    ∃ C ⊆ F, IsCompact C ∧ 0 < μ C ∧ ENNReal.ofReal d ≤ dimH C ∧
      ∀ i : ℕ, ∃ m, C ⊆ heavySet μ (d + 1/(i+1)) m := by
  have hF0 : μ F / 2 ≠ 0 := by
    simp only [ne_eq, ENNReal.div_eq_zero_iff, ENNReal.ofNat_ne_top, or_false]; exact hμF.ne'
  obtain ⟨H, hHm, hH, hHh⟩ := heavy_good h hF0
  have hpos : 0 < μ (F ∩ H) := by
    by_contra h0
    push Not at h0
    have h0' : μ (F ∩ H) = 0 := le_antisymm h0 zero_le
    have e := measure_inter_add_sdiff (μ := μ) F hHm
    have hd : μ (F \ H) ≤ μ F / 2 := (measure_mono (fun z hz => hz.2)).trans hH
    rw [h0', zero_add] at e
    have := ENNReal.half_lt_self hμF.ne' (measure_ne_top μ F)
    rw [← e] at this
    exact absurd hd (not_le.mpr (e ▸ this))
  obtain ⟨C, hCs, hC, hCpos⟩ :=
    (hF.inter hHm).exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hpos
  refine ⟨C, hCs.trans inter_subset_left, hC, hCpos, ?_, fun i => ?_⟩
  · refine dimH_ge_of_exact (ν := μ.restrict C) Measure.restrict_le_self ?_ hC.isClosed ?_ h
    · intro h0
      have := congrArg (fun ν : Measure X => ν univ) h0
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
      exact hCpos.ne' this
    · rw [Measure.restrict_apply' hC.measurableSet, compl_inter_self, measure_empty]
  · obtain ⟨m, hm⟩ := hHh i
    exact ⟨m, (hCs.trans inter_subset_right).trans hm⟩

end Generic

/-! ### Heights on the horizontal axis -/

/-- Heights are placed on the horizontal axis. -/
def emb (y : ℝ) : Plane := (y, 0)

lemma isometry_emb : Isometry emb :=
  Isometry.of_dist_eq fun x y => by simp [emb, Prod.dist_eq]

lemma lip_emb : LipschitzWith 1 emb := isometry_emb.lipschitz

lemma dimH_emb (S : Set ℝ) : dimH (emb '' S) = dimH S := isometry_emb.dimH_image S

lemma emb_usq {S : Set ℝ} (hS : S ⊆ Icc 0 1) : emb '' S ⊆ USq := by
  rintro _ ⟨y, hy, rfl⟩; exact ⟨hS hy, by simp [emb]⟩

/-- Upper box dimension of a set of heights (closed intervals of length `r`). -/
def ubox1 (S : Set ℝ) : ℝ≥0∞ := ubox (emb '' S)

/-- Lower box dimension of a set of heights. -/
def lbox1 (S : Set ℝ) : ℝ≥0∞ := lbox (emb '' S)

/-! ### The strengthened set `K` -/

variable {a : ℝ}

/-- **The strengthened `K`.** A compact set of positive length on which both natural minima
are attained and both upper box dimensions are at most the natural dimensions. -/
theorem exists_K_box (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc 0 1 ∧ 0 < volume K ∧
      dimH (Gs a K) = ENNReal.ofReal dG ∧ ubox (Gs a K) ≤ ENNReal.ofReal dG ∧
      dimH (fn a '' K) = ENNReal.ofReal dV ∧ ubox1 (fn a '' K) ≤ ENNReal.ofReal dV := by
  have := isProb_dGmeas ha0 ha1
  have := isProb_dVmeas ha0 ha1
  have hdG0 := exactDim_nonneg hdG
  have hdV0 := exactDim_nonneg hdV
  have hq : ENNReal.ofReal (1/4) ≠ 0 := by simp
  obtain ⟨HG, hHGm, hHG, hHGh⟩ := heavy_good hdG hq
  obtain ⟨HV, hHVm, hHV, hHVh⟩ := heavy_good hdV hq
  have hgm := (continuous_gcl ha0 ha1).measurable
  have hvm := (continuous_vcl ha0 ha1).measurable
  set ν := volume.restrict (Icc (0:ℝ) 1)
  set A := gcl a ⁻¹' HG ∩ vcl a ⁻¹' HV
  have hAm : MeasurableSet A := (hgm hHGm).inter (hvm hHVm)
  have hG' : ν (gcl a ⁻¹' HG)ᶜ ≤ ENNReal.ofReal (1/4) := by
    have : dGmeas a HGᶜ = ν (gcl a ⁻¹' HG)ᶜ := by
      rw [dGmeas_eq_restr, restrG_eq measurableSet_Icc subset_rfl,
        Measure.map_apply hgm hHGm.compl, preimage_compl]
    rw [← this]; exact hHG
  have hV' : ν (vcl a ⁻¹' HV)ᶜ ≤ ENNReal.ofReal (1/4) := by
    have : dVmeas a HVᶜ = ν (vcl a ⁻¹' HV)ᶜ := by
      rw [dVmeas_eq_restr, restrV_eq measurableSet_Icc subset_rfl,
        Measure.map_apply hvm hHVm.compl, preimage_compl]
    rw [← this]; exact hHV
  have hνA : 0 < ν A := by
    have h1 : ν univ = 1 := by simp [ν]
    have h2 : ν Aᶜ ≤ ENNReal.ofReal (1/2) := by
      rw [compl_inter]
      calc ν ((gcl a ⁻¹' HG)ᶜ ∪ (vcl a ⁻¹' HV)ᶜ) ≤ ν (gcl a ⁻¹' HG)ᶜ + ν (vcl a ⁻¹' HV)ᶜ :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (1/4) + ENNReal.ofReal (1/4) := add_le_add hG' hV'
        _ = ENNReal.ofReal (1/2) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    by_contra h0
    push Not at h0
    have h0' : ν A = 0 := le_antisymm h0 zero_le
    have e := measure_add_measure_compl (μ := ν) hAm
    rw [h0', zero_add, h1] at e
    have : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1/2) := e ▸ h2
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    norm_num at this
  rw [Measure.restrict_apply hAm] at hνA
  obtain ⟨K, hKA, hK, hKpos⟩ := (hAm.inter measurableSet_Icc).exists_lt_isCompact_of_ne_top
    (ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)) hνA
  have hK1 : K ⊆ Icc 0 1 := hKA.trans inter_subset_right
  have hKG : gcl a '' K ⊆ HG := by
    rintro _ ⟨x, hx, rfl⟩; exact (hKA hx).1.1
  have hKV : vcl a '' K ⊆ HV := by
    rintro _ ⟨x, hx, rfl⟩; exact (hKA hx).1.2
  have hnat := dimH_ge_natural ha0 ha1 hK.measurableSet hK1 hKpos hdG hdV
  have hGU : Gs a K ⊆ USq := (Gs_sub_graph hK1).trans (graph_sub_usq ha0 ha1)
  have hVI : fn a '' K ⊆ Icc 0 1 := by
    rintro _ ⟨x, hx, rfl⟩; exact fn_mem ha0 ha1 (hK1 hx)
  have hubG : ubox (Gs a K) ≤ ENNReal.ofReal dG := by
    rw [Gs_eq_image_gcl hK1, ← image_id (gcl a '' K)]
    refine ubox_le_of_heavy (dGmeas a) hdG0 (fun i => ?_) LipschitzWith.id ?_
    · obtain ⟨m, hm⟩ := hHGh i; exact ⟨m, hKG.trans hm⟩
    · rw [image_id, ← Gs_eq_image_gcl hK1]; exact hGU
  have hubV : ubox1 (fn a '' K) ≤ ENNReal.ofReal dV := by
    unfold ubox1
    rw [V_eq_image_vcl hK1]
    refine ubox_le_of_heavy (dVmeas a) hdV0 (fun i => ?_) lip_emb ?_
    · obtain ⟨m, hm⟩ := hHVh i; exact ⟨m, hKV.trans hm⟩
    · rw [← V_eq_image_vcl hK1]; exact emb_usq hVI
  refine ⟨K, hK, hK1, hKpos, le_antisymm ?_ hnat.1, hubG, le_antisymm ?_ hnat.2, hubV⟩
  · exact ((dimH_le_lbox hGU).trans (lbox_le_ubox _)).trans hubG
  · rw [← dimH_emb]
    exact ((dimH_le_lbox (emb_usq hVI)).trans (lbox_le_ubox _)).trans hubV

/-! ### Graph pieces and Cantor height sets -/

/-- A compact graph piece of a block law, with upper box dimension at most its dimension. -/
theorem exists_compact_piece_box {N : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (hN : 1 ≤ N)
    {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 ≤ s)
    (hex : ExactDim (gmeas ha0 ha1 hh hN hP h1) s) :
    ∃ T : Set ℝ, IsCompact T ∧ T ⊆ Icc 0 1 ∧ dimH (Gs a T) = ENNReal.ofReal s ∧
      ubox (Gs a T) ≤ ENNReal.ofReal s := by
  set μ := gmeas ha0 ha1 hh hN hP h1
  have : IsProbabilityMeasure μ := isProb_gmeas ha0 ha1 hh hN hP h1
  have hgc := (graph_compact ha0 ha1).isClosed
  have hpos : 0 < μ (graph a) := by
    have : μ (graph a) = 1 :=
      (prob_compl_eq_zero_iff hgc.measurableSet).mp (gmeas_graph_compl ha0 ha1 hh hN hP h1)
    rw [this]; exact one_pos
  obtain ⟨C, hCg, hC, -, hCd, hCh⟩ := exists_heavy_piece hex hgc.measurableSet hpos
  set T := Prod.fst '' C
  have hT : IsCompact T := hC.image continuous_fst
  have hT1 : T ⊆ Icc 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hCg hp
    exact hx
  have hGT : Gs a T = C := by
    ext p
    constructor
    · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨y, _, rfl⟩ := hCg hq
      exact hq
    · intro hp
      obtain ⟨x, _, rfl⟩ := hCg hp
      exact ⟨x, ⟨(x, fn a x), hp, rfl⟩, rfl⟩
  have hCU : C ⊆ USq := hCg.trans (graph_sub_usq ha0 ha1)
  have hub : ubox C ≤ ENNReal.ofReal s := by
    rw [← image_id C]
    exact ubox_le_of_heavy μ hs hCh LipschitzWith.id (by rw [image_id]; exact hCU)
  refine ⟨T, hT, hT1, ?_, hGT ▸ hub⟩
  rw [hGT]
  exact le_antisymm (((dimH_le_lbox hCU).trans (lbox_le_ubox _)).trans hub) hCd

/-- **Graph pieces with equal Hausdorff and upper box dimensions.** -/
theorem exists_piece_box (ha12 : 1/2 < a) (ha1 : a < 1) {s : ℝ} (hs0 : 0 < s) (hsD : s < hdim a) :
    ∃ T : Set ℝ, IsCompact T ∧ T ⊆ Icc 0 1 ∧ dimH (Gs a T) = ENNReal.ofReal s ∧
      ubox (Gs a T) ≤ ENNReal.ofReal s := by
  have ha0 : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  obtain ⟨v, ⟨N, hN, P, hP, h1, rfl⟩, hsv, -⟩ := (hdim_isLUB ha12 ha1).exists_between hsD
  haveI := nonempty_BAlph h1
  obtain ⟨w0, hw0⟩ : ∃ w0, 0 < P w0 := by
    obtain ⟨ω⟩ := nonempty_BAlph h1
    exact ⟨ω.1, pos_BAlph ω⟩
  rw [blockSys_eq_vsys ha1 hN hP h1 ha12] at hsv
  obtain ⟨t, ht⟩ := exists_famF_eq hP h1 hw0 ha0 ha1 hh hN hs0 hsv
  have hP' := Pint_nonneg (w0 := w0) hP t.2.1.le t.2.2
  have h1' := Pint_sum (w0 := w0) h1 (t:ℝ)
  haveI := nonempty_BAlph h1'
  have hF : Ffun N (ent (Pint P w0 t) id) (vsys ha0 ha1 hh hN (Pint P w0 t) hP' h1').chi
      (vsys ha0 ha1 hh hN (Pint P w0 t) hP' h1').Istar = s := by
    rw [Ffun_Pint hP h1 hw0 ha0 ha1 hh hN t]; exact ht
  have hex := graph_measure_exact ha0 ha1 hh hN hP' h1'
  rw [hF] at hex
  exact exists_compact_piece_box ha0 ha1 hh hN hP' h1' hs0.le hex

/-- **Height sets with equal Hausdorff and upper box dimensions.** -/
theorem exists_cantor_box {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : Set ℝ, IsCompact C ∧ C ⊆ Icc 0 1 ∧ dimH C = ENNReal.ofReal s ∧
      ubox1 C ≤ ENNReal.ofReal s := by
  set ρ := (1/2:ℝ) ^ (1/s)
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < 1/2 := by
    have : (1/2:ℝ) ^ (1/s) < (1/2) ^ (1:ℝ) :=
      rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by rw [lt_div_iff₀ hs0]; linarith)
    rw [rpow_one] at this; exact this
  set S := cantorSys hρ0 hρ
  have hL : 0 < log (1 / ρ) := log_pos (by rw [one_div, one_lt_inv₀ hρ0]; linarith)
  have hl2 : log 2 < log (1 / ρ) :=
    log_lt_log (by norm_num) (by rw [one_div, lt_inv_comm₀ (by norm_num) hρ0]; linarith)
  have e : log (1 / ρ) = log 2 / s := by
    simp only [ρ]
    rw [one_div ((1/2:ℝ) ^ (1/s)), log_inv, log_rpow (by norm_num), one_div (2:ℝ), log_inv]
    ring
  have hx : log 2 / log (1 / ρ) = s := by rw [e]; field_simp
  have hex := S.nu_exact
  have hI : S.Istar / S.chi = s := by
    rw [S.Istar_eq_min, cantor_hrate, cantor_chi, min_eq_right hl2.le, hx]
  rw [hI] at hex
  have hcl := (isCompact_cantorSet hρ0 hρ).isClosed
  have hfull : S.nu (cantorSet hρ0 hρ)ᶜ = 0 := by
    rw [S.nu_apply hcl.measurableSet.compl]
    convert measure_empty (μ := S.seqM)
    ext ω; simp only [cantorSet, mem_preimage, mem_compl_iff, mem_range, mem_empty_iff_false,
      iff_false, not_not]
    exact ⟨ω, rfl⟩
  have hpos : 0 < S.nu (cantorSet hρ0 hρ) := by
    rw [(prob_compl_eq_zero_iff hcl.measurableSet).mp hfull]; exact one_pos
  obtain ⟨C, hCs, hC, -, hCd, hCh⟩ := exists_heavy_piece hex hcl.measurableSet hpos
  have hC1 : C ⊆ Icc 0 1 := hCs.trans (cantorSet_sub hρ0 hρ)
  have hub : ubox1 C ≤ ENNReal.ofReal s :=
    ubox_le_of_heavy S.nu hs0.le hCh lip_emb (emb_usq hC1)
  refine ⟨C, hC, hC1, le_antisymm ?_ hCd, hub⟩
  rw [← dimH_emb]
  exact ((dimH_le_lbox (emb_usq hC1)).trans (lbox_le_ubox _)).trans hub

end
end Okamoto
