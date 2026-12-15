import Okamoto.BoxR2
/-!
# Theorem 20: countable sets with prescribed box dimensions

Abstract version of the column construction.  Let `S n` be nested compact pieces of the
unit square containing the origin, shrinking to it, whose covering numbers at the ternary
mesh `3^{-n}` are of order `3^{vn}` (up to subexponential losses from below).  A maximal
`3^{-n}`-separated subset `F n` of each `S n` is taken.  Then
* `insert 0 (⋃ n, F n)` is countable, has `N(r) = O(r^{-v})`, and lower box dimension `≥ v`;
* along a sparse sequence `n_i` (with `S (n_{i+1})` inside a square of side `3^{-i n_i}`)
  the subfamily has upper box dimension `v` and covering numbers `O(r^{-ε})` at the scales
  `3^{-i n_i}`, for every `ε > 0`.
Finally a set `A` with `dim_H A = s ≥ ubox A`, a set as in the first item with exponent `t`
and a set as in the second with exponent `u` form a union with the triple `(s, t, u)`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Elementary facts -/

lemma ofReal_le_of_forall_sub {X : ℝ≥0∞} {t : ℝ}
    (h : ∀ ε > 0, ε < t → ENNReal.ofReal (t - ε) ≤ X) : ENNReal.ofReal t ≤ X := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0:ℝ) < ε := hε
  rcases lt_or_ge (ε:ℝ) t with hlt | hge
  · calc ENNReal.ofReal t = ENNReal.ofReal ((t - ε) + ε) := by ring_nf
      _ ≤ ENNReal.ofReal (t - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ ≤ X + ε := by rw [ENNReal.ofReal_coe_nnreal]; gcongr; exact h ε hε' hlt
  · calc ENNReal.ofReal t ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hge
      _ = ε := ENNReal.ofReal_coe_nnreal
      _ ≤ X + ε := le_add_self

lemma mesh_rpow_neg (v : ℝ) (m : ℕ) : (mesh m) ^ (-v) = ((3:ℝ) ^ v) ^ m := by
  rw [mesh, one_div, inv_rpow (by positivity), rpow_neg (by positivity), inv_inv,
    ← rpow_natCast (3:ℝ) m, ← rpow_mul (by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num),
    mul_comm]

lemma mesh_anti {m n : ℕ} (h : m ≤ n) : mesh n ≤ mesh m := by
  unfold mesh
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

lemma mesh_le_one (n : ℕ) : mesh n ≤ 1 := by
  have := mesh_anti (Nat.zero_le n); simpa [mesh] using this

lemma tendsto_mesh_nhdsGT {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun i => mesh (f i)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨mesh_tendsto.comp hf, Eventually.of_forall fun i => mesh_pos _⟩

lemma dist_le_of_mem_square {x y : Plane} {u v ρ : ℝ} (hx : x ∈ square u v ρ)
    (hy : y ∈ square u v ρ) : dist x y ≤ ρ := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
  obtain ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ := hy
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma square_usq {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : square 0 0 ρ ⊆ USq := by
  rintro z ⟨⟨h2, h3⟩, ⟨h4, h5⟩⟩
  exact ⟨⟨h2, by linarith⟩, ⟨h4, by linarith⟩⟩

lemma zero_mem_square {ρ : ℝ} (h0 : 0 ≤ ρ) : (0:Plane) ∈ square 0 0 ρ :=
  ⟨⟨le_rfl, by simpa using h0⟩, ⟨le_rfl, by simpa using h0⟩⟩

lemma coverNum_finset_le (F : Finset Plane) {r : ℝ} (hr : 0 ≤ r) :
    coverNum (F : Set Plane) r ≤ F.card :=
  coverNum_le F fun z hz =>
    mem_iUnion₂.mpr ⟨z, hz, ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩

/-! ### Separated sets -/

lemma sep_card_le {F : Finset Plane} {E : Set Plane} {r ρ : ℝ} (hF : ↑F ⊆ E)
    (hsep : (F : Set Plane).Pairwise (fun x y => r < dist x y)) (hρ : ρ ≤ r)
    (t : Finset Plane) (ht : E ⊆ ⋃ p ∈ t, square p.1 p.2 ρ) : F.card ≤ t.card := by
  classical
  have hp : ∀ x ∈ F, ∃ p ∈ t, x ∈ square p.1 p.2 ρ := fun x hx => by
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp (ht (hF hx)); exact ⟨p, hp, h⟩
  choose! g hg1 hg2 using hp
  refine Finset.card_le_card_of_injOn g (fun x hx => hg1 x hx) ?_
  intro x hx y hy hxy
  by_contra hne
  have h1 := hsep hx hy hne
  have hy' : y ∈ square (g x).1 (g x).2 ρ := by rw [hxy]; exact hg2 y hy
  have := dist_le_of_mem_square (hg2 x hx) hy'
  linarith

lemma sep_card_le_coverNum {F : Finset Plane} {E : Set Plane} {r ρ : ℝ} (hF : ↑F ⊆ E)
    (hE : E ⊆ USq) (hsep : (F : Set Plane).Pairwise (fun x y => r < dist x y)) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ r) : F.card ≤ coverNum E ρ := by
  obtain ⟨t0, ht0⟩ := usq_cov hE hρ0
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 ht0
  exact (sep_card_le hF hsep hρ t ht).trans htc

/-- A maximal `r`-separated subset. -/
lemma exists_max_sep {S : Set Plane} (hS : S ⊆ USq) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset Plane, ↑F ⊆ S ∧ (F : Set Plane).Pairwise (fun x y => r < dist x y) ∧
      ∀ z ∈ S, ∃ x ∈ F, dist z x ≤ r := by
  classical
  obtain ⟨t0, ht0⟩ := usq_cov hS hr
  set K := t0.card
  set P : ℕ → Prop := fun n => ∃ F : Finset Plane, ↑F ⊆ S ∧
    (F : Set Plane).Pairwise (fun x y => r < dist x y) ∧ F.card = n
  have hle : ∀ n, P n → n ≤ K := by
    rintro n ⟨F, hFS, hsep, rfl⟩
    exact sep_card_le hFS hsep le_rfl t0 ht0
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨F, hFS, hsep, hcard⟩ := Nat.findGreatest_spec (P := P) (zero_le) hP0
  refine ⟨F, hFS, hsep, fun z hz => ?_⟩
  by_contra hfar
  push Not at hfar
  have hzF : z ∉ F := fun h => by have := hfar z h; rw [dist_self] at this; linarith
  have hP1 : P (F.card + 1) := by
    refine ⟨insert z F, ?_, ?_, Finset.card_insert_of_notMem hzF⟩
    · rw [Finset.coe_insert]; exact insert_subset hz hFS
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hsep, fun b hb _ => ⟨hfar b hb, by rw [dist_comm]; exact hfar b hb⟩⟩
  have hgt : Nat.findGreatest P K < F.card + 1 := lt_of_eq_of_lt hcard.symm (Nat.lt_succ_self _)
  exact Nat.findGreatest_is_greatest hgt (hle _ hP1) hP1

lemma coverNum_le_of_balls {S : Set Plane} {F : Finset Plane} {r : ℝ}
    (h : ∀ z ∈ S, ∃ x ∈ F, dist z x ≤ r) : coverNum S (2*r) ≤ F.card := by
  classical
  refine (coverNum_le (F.image fun x => (x.1 - r, x.2 - r)) ?_).trans Finset.card_image_le
  intro z hz
  obtain ⟨x, hx, hd⟩ := h z hz
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hd
  refine mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hx, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only <;> linarith [hd.1.1, hd.1.2, hd.2.1, hd.2.2]

/-! ### Depth functions -/

/-- The depth `min(n, ⌈τ n⌉ + ⌊√n⌋)`. -/
def kdep (τ : ℝ) (n : ℕ) : ℕ := min n (⌈τ * n⌉₊ + Nat.sqrt n)

lemma kdep_le (τ : ℝ) (n : ℕ) : kdep τ n ≤ n := min_le_left _ _

lemma le_kdep {τ : ℝ} (hτ1 : τ ≤ 1) (n : ℕ) : τ * n ≤ kdep τ n := by
  unfold kdep
  rcases min_choice n (⌈τ * n⌉₊ + Nat.sqrt n) with h | h <;> rw [h]
  · push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · push_cast; nlinarith [Nat.le_ceil (τ * n), (Nat.cast_nonneg (Nat.sqrt n) : (0:ℝ) ≤ _)]

lemma kdep_le' {τ : ℝ} (hτ0 : 0 ≤ τ) (n : ℕ) : (kdep τ n : ℝ) ≤ τ * n + 1 + Nat.sqrt n := by
  have h1 : (kdep τ n : ℝ) ≤ ⌈τ * n⌉₊ + Nat.sqrt n := by
    exact_mod_cast (min_le_right _ _ : kdep τ n ≤ _)
  have h2 := Nat.ceil_lt_add_one (mul_nonneg hτ0 (Nat.cast_nonneg n))
  linarith

lemma kdep_mono {τ : ℝ} (hτ0 : 0 ≤ τ) : Monotone (kdep τ) := by
  intro m n hmn
  unfold kdep
  refine min_le_min hmn (Nat.add_le_add (Nat.ceil_mono ?_) (Nat.sqrt_le_sqrt hmn))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) hτ0

lemma kdep_tendsto (τ : ℝ) : Tendsto (kdep τ) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M => ⟨M * M + M, fun n hn => ?_⟩
  unfold kdep
  refine le_min (by nlinarith) (le_add_left (Nat.le_sqrt.mpr (by omega)))

/-- Subexponential losses: `L(1+√n) + B ≤ εn` eventually. -/
lemma subexp {L B ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, L * (1 + Nat.sqrt n) + B ≤ ε * n := by
  set K : ℕ := ⌈2 * L / ε⌉₊ + 1
  filter_upwards [eventually_ge_atTop (K * K), eventually_ge_atTop ⌈2 * (L + |B|) / ε⌉₊]
    with n h1 h2
  have hs : K ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
  have hss : ((Nat.sqrt n : ℕ) : ℝ) * Nat.sqrt n ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hK : 2 * L / ε ≤ K := by
    have := Nat.le_ceil (2 * L / ε); push_cast [K]; linarith
  have hK' : L ≤ ε / 2 * K := by
    rw [div_le_iff₀ hε] at hK; linarith
  have hsK : (K : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hs
  have h3 : L * Nat.sqrt n ≤ ε / 2 * n := by
    calc L * Nat.sqrt n ≤ ε / 2 * K * Nat.sqrt n :=
          mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _)
      _ ≤ ε / 2 * (Nat.sqrt n * Nat.sqrt n) := by
          rw [mul_assoc]; gcongr
      _ ≤ ε / 2 * n := by gcongr
  have h4 : 2 * (L + |B|) / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h2)
  rw [div_le_iff₀ hε] at h4
  have := le_abs_self B
  nlinarith

/-! ### The abstract family -/

section Family
variable {S : ℕ → Set Plane} (hU : ∀ n, S n ⊆ USq)

/-- A maximal `3^{-n}`-separated subset of `S n`. -/
def sepF (n : ℕ) : Finset Plane := (exists_max_sep (hU n) (mesh_pos n)).choose

lemma sepF_sub (n : ℕ) : (sepF hU n : Set Plane) ⊆ S n :=
  (exists_max_sep (hU n) (mesh_pos n)).choose_spec.1

lemma sepF_sep (n : ℕ) : (sepF hU n : Set Plane).Pairwise (fun x y => mesh n < dist x y) :=
  (exists_max_sep (hU n) (mesh_pos n)).choose_spec.2.1

lemma sepF_cov (n : ℕ) : ∀ z ∈ S n, ∃ x ∈ sepF hU n, dist z x ≤ mesh n :=
  (exists_max_sep (hU n) (mesh_pos n)).choose_spec.2.2

lemma card_sepF_le (n : ℕ) : (sepF hU n).card ≤ coverNum (S n) (mesh n) :=
  sep_card_le_coverNum (sepF_sub hU n) (hU n) (sepF_sep hU n) (mesh_pos n) le_rfl

lemma cover_le_card_sepF (n : ℕ) : coverNum (S n) (mesh n) ≤ 4 * (sepF hU n).card :=
  (coverNum_le_four (mesh_pos n) (hU n)).trans
    (Nat.mul_le_mul_left _ (coverNum_le_of_balls (sepF_cov hU n)))

/-- All indices. -/
def sepU : Set Plane := insert 0 (⋃ n, (sepF hU n : Set Plane))

/-- A subfamily of indices. -/
def sepW (ns : ℕ → ℕ) : Set Plane := insert 0 (⋃ i, (sepF hU (ns i) : Set Plane))

lemma sepU_usq : sepU hU ⊆ USq := by
  rintro z (rfl | hz)
  · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hz; exact hU n (sepF_sub hU n hn)

lemma sepW_sub (ns : ℕ → ℕ) : sepW hU ns ⊆ sepU hU := by
  rintro z (rfl | hz)
  · exact mem_insert _ _
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz; exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨_, hi⟩)

lemma sepW_usq (ns : ℕ → ℕ) : sepW hU ns ⊆ USq := (sepW_sub hU ns).trans (sepU_usq hU)

lemma sepU_countable : (sepU hU).Countable :=
  (countable_iUnion fun n => (sepF hU n).finite_toSet.countable).insert _

lemma sepW_countable (ns : ℕ → ℕ) : (sepW hU ns).Countable :=
  (sepU_countable hU).mono (sepW_sub hU ns)

lemma card_sepF_le_of {E : Set Plane} {n : ℕ} (hE : (sepF hU n : Set Plane) ⊆ E) (hEU : E ⊆ USq)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ mesh n) : (sepF hU n).card ≤ coverNum E ρ :=
  sep_card_le_coverNum hE hEU (sepF_sep hU n) hρ0 hρ

variable {v C : ℝ} (hS0 : ∀ n, (0:Plane) ∈ S n) (hanti : Antitone S) (hv : 0 < v)
  (hup : ∀ n, (coverNum (S n) (mesh n) : ℝ) ≤ C * ((3:ℝ) ^ v) ^ n)
include hS0 hanti hv hup

/-- **Upper bound for all indices.** -/
theorem sepU_upper : ∃ C' : ℝ, ∀ r ∈ Ioo (0:ℝ) 1, (coverNum (sepU hU) r : ℝ) ≤ C' * r ^ (-v) := by
  set q := (3:ℝ) ^ v
  have hq : 1 < q := one_lt_rpow (by norm_num) hv
  have hC : 0 ≤ C := by
    have := hup 0; simp only [pow_zero, mul_one] at this; exact (Nat.cast_nonneg _).trans this
  refine ⟨C * q ^ 2 / (q - 1), fun r hr => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := between_mesh hr.1 hr.2
  have hsub : sepU hU ⊆ (⋃ n ∈ Finset.range (m+1), (sepF hU n : Set Plane)) ∪ S (m+1) := by
    rintro z (rfl | hz)
    · exact Or.inr (hS0 _)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      rcases le_or_gt n m with h | h
      · exact Or.inl (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), hn⟩)
      · exact Or.inr (hanti (show m + 1 ≤ n by omega) (sepF_sub hU n hn))
  have hFU : ∀ n, (sepF hU n : Set Plane) ⊆ USq := fun n => (sepF_sub hU n).trans (hU n)
  have h1 : coverNum (sepU hU) r ≤
      ∑ n ∈ Finset.range (m+1), coverNum (sepF hU n : Set Plane) r + coverNum (S (m+1)) r := by
    refine (coverNum_mono hsub (usq_cov (union_subset (iUnion₂_subset fun n _ => hFU n)
      (hU _)) hr.1)).trans ?_
    refine (coverNum_union_usq (iUnion₂_subset fun n _ => hFU n) (hU _) hr.1).trans ?_
    exact Nat.add_le_add_right (coverNum_biUnion_le _ _ hr.1 fun n _ => hFU n) _
  have h2 : ∀ n, (coverNum (sepF hU n : Set Plane) r : ℝ) ≤ C * q ^ n := fun n =>
    (Nat.cast_le.mpr ((coverNum_finset_le _ hr.1.le).trans (card_sepF_le hU n))).trans (hup n)
  have h3 : (coverNum (S (m+1)) r : ℝ) ≤ C * q ^ (m+1) :=
    (Nat.cast_le.mpr (coverNum_anti hm1 (usq_cov (hU _) (mesh_pos _)))).trans (hup _)
  have hgeom : ∑ n ∈ Finset.range (m+2), q ^ n ≤ q ^ (m+2) / (q - 1) := by
    rw [geom_sum_eq hq.ne', div_le_div_iff_of_pos_right (by linarith)]; linarith
  have hr' : q ^ m ≤ r ^ (-v) := by
    rw [← mesh_rpow_neg]; exact rpow_le_rpow_of_nonpos hr.1 hm2 (by linarith)
  calc (coverNum (sepU hU) r : ℝ)
      ≤ ∑ n ∈ Finset.range (m+1), (coverNum (sepF hU n : Set Plane) r : ℝ) +
          coverNum (S (m+1)) r := by exact_mod_cast h1
    _ ≤ ∑ n ∈ Finset.range (m+1), C * q ^ n + C * q ^ (m+1) :=
        add_le_add (Finset.sum_le_sum fun n _ => h2 n) h3
    _ = C * ∑ n ∈ Finset.range (m+2), q ^ n := by
        rw [Finset.sum_range_succ _ (m+1), ← Finset.mul_sum, mul_add]
    _ ≤ C * (q ^ (m+2) / (q - 1)) := mul_le_mul_of_nonneg_left hgeom hC
    _ = C * q ^ 2 / (q - 1) * q ^ m := by rw [pow_add]; ring
    _ ≤ C * q ^ 2 / (q - 1) * r ^ (-v) :=
        mul_le_mul_of_nonneg_left hr' (div_nonneg (by positivity) (by linarith))

theorem ubox_sepU : ubox (sepU hU) ≤ ENNReal.ofReal v := by
  obtain ⟨C', hC'⟩ := sepU_upper hU hS0 hanti hv hup
  exact ubox_le_of_bound hv.le (eventually_Ioo.mono fun r hr => hC' r hr)

omit hup in
/-- **Lower bound for all indices.** -/
theorem lbox_sepU (hlow : ∀ ε > 0, ∀ᶠ n in atTop, 4 * ((3:ℝ) ^ (v - ε)) ^ n ≤ coverNum (S n) (mesh n)) :
    ENNReal.ofReal v ≤ lbox (sepU hU) := by
  refine ofReal_le_of_forall_sub fun ε hε hεv => ?_
  set w := v - ε
  have hw : 0 < w := by simp only [w]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow ε hε)
  refine le_lbox_of_bound (c := (3:ℝ) ^ (-w)) (by positivity) ?_
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), r < mesh N :=
    nhdsWithin_le_nhds (gt_mem_nhds (mesh_pos N))
  filter_upwards [hev, eventually_Ioo] with r hr hr1
  obtain ⟨m, hm1, hm2⟩ := between_mesh hr1.1 hr1.2
  have hmN : N ≤ m := by
    by_contra h; push Not at h
    have := mesh_anti (show m + 1 ≤ N by omega); linarith
  have hc1 : (coverNum (S m) (mesh m) : ℝ) ≤ 4 * (sepF hU m).card := by
    exact_mod_cast cover_le_card_sepF hU m
  have hc2 : (sepF hU m).card ≤ coverNum (sepU hU) r :=
    card_sepF_le_of hU (fun z hz => mem_insert_of_mem _ (mem_iUnion.mpr ⟨m, hz⟩))
      (sepU_usq hU) hr1.1 hm2
  have hlow' := hN m hmN
  have hb : ((3:ℝ) ^ w) ^ m ≤ (sepF hU m).card := by linarith
  calc (3:ℝ) ^ (-w) * r ^ (-w) ≤ (3:ℝ) ^ (-w) * mesh (m+1) ^ (-w) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (mesh_pos _) hm1 (by linarith))
          (by positivity)
    _ = ((3:ℝ) ^ w) ^ m := by
        rw [mesh_rpow_neg, pow_succ, rpow_neg (by norm_num)]
        field_simp
    _ ≤ (sepF hU m).card := hb
    _ ≤ coverNum (sepU hU) r := by exact_mod_cast hc2

omit hup hS0 hanti in
/-- **The sparse subfamily reaches the upper exponent.** -/
theorem le_ubox_sepW {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hlow : ∀ ε > 0, ∀ᶠ n in atTop, 4 * ((3:ℝ) ^ (v - ε)) ^ n ≤ coverNum (S n) (mesh n)) :
    ENNReal.ofReal v ≤ ubox (sepW hU ns) := by
  refine ofReal_le_of_forall_sub fun ε hε hεv => ?_
  set w := v - ε
  have hw : 0 < w := by simp only [w]; linarith
  refine le_ubox_of_frequently (c := 1) one_pos ?_
  refine (tendsto_mesh_nhdsGT hns.tendsto_atTop).frequently (Eventually.frequently ?_)
  refine (hns.tendsto_atTop.eventually (hlow ε hε)).mono fun i hi => ?_
  have hc1 : (coverNum (S (ns i)) (mesh (ns i)) : ℝ) ≤ 4 * (sepF hU (ns i)).card := by
    exact_mod_cast cover_le_card_sepF hU (ns i)
  have hc2 : (sepF hU (ns i)).card ≤ coverNum (sepW hU ns) (mesh (ns i)) :=
    card_sepF_le_of hU (fun z hz => mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, hz⟩))
      (sepW_usq hU ns) (mesh_pos _) le_rfl
  rw [one_mul, mesh_rpow_neg]
  calc ((3:ℝ) ^ w) ^ ns i ≤ (sepF hU (ns i)).card := by linarith
    _ ≤ _ := by exact_mod_cast hc2

omit hS0 in
/-- **The sparse subfamily is cheap at the scales `3^{-i n_i}`.** -/
theorem sepW_small {ρ : ℕ → ℝ} (hsq : ∀ n, S n ⊆ square 0 0 (ρ n)) {ns : ℕ → ℕ}
    (hns : StrictMono ns) (hnsi : ∀ i, i ≤ ns i) (hρns : ∀ i, ρ (ns (i+1)) ≤ mesh (i * ns i)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ r in 𝓝[>] (0:ℝ), (coverNum (sepW hU ns) r : ℝ) ≤ (C + 1) * r ^ (-ε) := by
  intro ε hε
  set q := (3:ℝ) ^ v
  have hq : 1 < q := one_lt_rpow (by norm_num) hv
  have hC : 0 ≤ C := by
    have := hup 0; simp only [pow_zero, mul_one] at this; exact (Nat.cast_nonneg _).trans this
  have hii : Tendsto (fun i => i * ns i) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right i (lt_of_lt_of_le h (hnsi i))
  refine (tendsto_mesh_nhdsGT hii).frequently ?_
  have hev : ∀ᶠ i : ℕ in atTop, 1 + v ≤ ε * i := by
    filter_upwards [eventually_ge_atTop ⌈(1 + v) / ε⌉₊] with i hi
    have := (Nat.le_ceil ((1+v)/ε)).trans (by exact_mod_cast hi : (⌈(1+v)/ε⌉₊ : ℝ) ≤ i)
    rwa [div_le_iff₀ hε, mul_comm] at this
  refine (hev.frequently).mono fun i hi => ?_
  set m := i * ns i
  have hFU : ∀ n, (sepF hU n : Set Plane) ⊆ USq := fun n => (sepF_sub hU n).trans (hU n)
  have hsqU : square 0 0 (mesh m) ⊆ USq := square_usq (mesh_pos m).le (mesh_le_one m)
  have hsub : sepW hU ns ⊆
      (⋃ j ∈ Finset.range (i+1), (sepF hU (ns j) : Set Plane)) ∪ square 0 0 (mesh m) := by
    rintro z (rfl | hz)
    · exact Or.inr (zero_mem_square (mesh_pos m).le)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      rcases le_or_gt j i with h | h
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), hj⟩)
      · refine Or.inr (square_mono' (hρns i) ?_)
        exact hsq _ (hanti (hns.monotone (show i + 1 ≤ j by omega)) (sepF_sub hU _ hj))
  have h1 : coverNum (sepW hU ns) (mesh m) ≤
      ∑ j ∈ Finset.range (i+1), (sepF hU (ns j)).card + 1 := by
    refine (coverNum_mono hsub (usq_cov (union_subset (iUnion₂_subset fun j _ => hFU _) hsqU)
      (mesh_pos m))).trans ?_
    refine (coverNum_union_usq (iUnion₂_subset fun j _ => hFU _) hsqU (mesh_pos m)).trans ?_
    refine Nat.add_le_add ((coverNum_biUnion_le _ _ (mesh_pos m) fun j _ => hFU _).trans
      (Finset.sum_le_sum fun j _ => coverNum_finset_le _ (mesh_pos m).le)) ?_
    exact coverNum_le_one (u := 0) (v := 0) subset_rfl
  have h2 : ∀ j ∈ Finset.range (i+1), ((sepF hU (ns j)).card : ℝ) ≤ C * q ^ ns i := by
    intro j hj
    refine (Nat.cast_le.mpr (card_sepF_le hU _)).trans ((hup _).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
      (hns.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) hC
  have h3 : ((i:ℝ) + 1) ≤ (3:ℝ) ^ ns i := by
    have : i + 1 ≤ 3 ^ i := Nat.lt_pow_self (by norm_num)
    calc ((i:ℝ) + 1) ≤ (3:ℝ) ^ i := by exact_mod_cast this
      _ ≤ (3:ℝ) ^ ns i := pow_le_pow_right₀ (by norm_num) (hnsi i)
  have h4 : 3 * q ≤ ((3:ℝ) ^ ε) ^ i := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), show (3:ℝ) * q = 3 ^ (1 + v) by
      rw [rpow_add (by norm_num), rpow_one]]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hi
  have hq1 : (1:ℝ) ≤ q ^ ns i := one_le_pow₀ hq.le
  calc (coverNum (sepW hU ns) (mesh m) : ℝ)
      ≤ ∑ j ∈ Finset.range (i+1), ((sepF hU (ns j)).card : ℝ) + 1 := by exact_mod_cast h1
    _ ≤ ∑ _j ∈ Finset.range (i+1), C * q ^ ns i + 1 := by gcongr with j hj; exact h2 j hj
    _ = (i + 1) * (C * q ^ ns i) + 1 := by rw [Finset.sum_const, Finset.card_range]; simp
    _ ≤ (C + 1) * ((i + 1) * q ^ ns i) := by nlinarith
    _ ≤ (C + 1) * ((3:ℝ) ^ ns i * q ^ ns i) := by gcongr
    _ = (C + 1) * (3 * q) ^ ns i := by rw [mul_pow]
    _ ≤ (C + 1) * (((3:ℝ) ^ ε) ^ i) ^ ns i := by gcongr
    _ = (C + 1) * mesh m ^ (-ε) := by rw [mesh_rpow_neg, ← pow_mul]

end Family

/-! ### Time sets -/

lemma isCompact_fst_insert {A : ℕ → Finset Plane} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hA : ∀ i, (A i : Set Plane) ⊆ square 0 0 (ε i)) :
    IsCompact (Prod.fst '' insert (0:Plane) (⋃ i, (A i : Set Plane))) := by
  rw [image_insert_eq, image_iUnion]
  refine isCompact_insert_iUnion (fun i => ((A i).finite_toSet.image _).isCompact) hε
    fun i => ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := hA i hp
  rw [mem_closedBall, Real.dist_eq, abs_le]
  simp only [Prod.fst_zero] at *
  constructor <;> linarith

/-- A sparse sequence of indices. -/
lemma exists_sparse {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ i, i ≤ ns i) ∧ ∀ i, ρ (ns (i+1)) ≤ mesh (i * ns i) := by
  have hnext : ∀ i k : ℕ, ∃ n, k < n ∧ i + 1 ≤ n ∧ ρ n ≤ mesh (i * k) := fun i k =>
    ((eventually_gt_atTop k).and ((eventually_ge_atTop (i+1)).and
      (hρ.eventually (ge_mem_nhds (mesh_pos (i * k)))))).exists
  choose nx hnx using hnext
  let ns : ℕ → ℕ := fun i => Nat.rec 0 (fun i k => nx i k) i
  have hs : ∀ i, ns (i+1) = nx i (ns i) := fun i => rfl
  refine ⟨ns, strictMono_nat_of_lt_succ fun i => by rw [hs]; exact (hnx i _).1, fun i => ?_,
    fun i => by rw [hs]; exact (hnx i _).2.2⟩
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => rw [hs]; exact (hnx i _).2.1

/-! ### Assembling three sets -/

/-- **Assembly.** `dim_H`, `lbox`, `ubox` of `A ∪ Ct ∪ Wu`. -/
theorem assemble {A Ct Wu : Set Plane} (hA : A ⊆ USq) (hCt : Ct ⊆ USq) (hWu : Wu ⊆ USq)
    (hCc : Ct.Countable) (hWc : Wu.Countable) {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (ht0 : 0 ≤ t) (hAd : dimH A = ENNReal.ofReal s) (hAb : ubox A ≤ ENNReal.ofReal s)
    (hCb : ∃ C : ℝ, ∀ r ∈ Ioo (0:ℝ) 1, (coverNum Ct r : ℝ) ≤ C * r ^ (-t))
    (hCl : ENNReal.ofReal t ≤ lbox Ct) (hWb : ubox Wu = ENNReal.ofReal u)
    (hWl : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ᶠ r in 𝓝[>] (0:ℝ), (coverNum Wu r : ℝ) ≤ C * r ^ (-ε)) :
    dimH (A ∪ Ct ∪ Wu) = ENNReal.ofReal s ∧ lbox (A ∪ Ct ∪ Wu) = ENNReal.ofReal t ∧
      ubox (A ∪ Ct ∪ Wu) = ENNReal.ofReal u := by
  have hAll : A ∪ Ct ∪ Wu ⊆ USq := union_subset (union_subset hA hCt) hWu
  obtain ⟨C, hC⟩ := hCb
  refine ⟨?_, le_antisymm ?_ ((hCl.trans (lbox_mono (subset_union_of_subset_left
    subset_union_right _) hAll))), le_antisymm ?_ (hWb ▸ ubox_mono subset_union_right hAll)⟩
  · rw [dimH_union, dimH_union, hCc.dimH_zero, hWc.dimH_zero, hAd]; simp
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0:ℝ) < ε := hε
    obtain ⟨C', hC'⟩ := hWl ε hε'
    have hA' := eventually_of_ubox_lt (E := A) (t := t + ε)
      (hAb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
    refine (lbox_le_of_frequently (C := 1 + C + C') (t := t + ε) (by linarith) ?_).trans ?_
    · refine (hC'.and_eventually (hA'.and eventually_Ioo)).mono fun r ⟨h3, h1, hr⟩ => ?_
      have hr1 : r ^ (-t) ≤ r ^ (-(t + ε)) :=
        rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (by linarith)
      have hr2 : r ^ (-(ε:ℝ)) ≤ r ^ (-(t + ε)) :=
        rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (by linarith)
      have h2 := hC r hr
      have hC0 : 0 ≤ C := by
        by_contra h; push Not at h
        have := (Nat.cast_nonneg (coverNum Ct r)).trans h2
        have := mul_neg_of_neg_of_pos h (rpow_pos_of_pos hr.1 (-t)); linarith
      have hC'0 : 0 ≤ C' := by
        by_contra h; push Not at h
        have := (Nat.cast_nonneg (coverNum Wu r)).trans h3
        have := mul_neg_of_neg_of_pos h (rpow_pos_of_pos hr.1 (-(ε:ℝ))); linarith
      have hu1 := coverNum_union_usq (union_subset hA hCt) hWu hr.1
      have hu2 := coverNum_union_usq hA hCt hr.1
      calc (coverNum (A ∪ Ct ∪ Wu) r : ℝ) ≤ coverNum A r + coverNum Ct r + coverNum Wu r := by
            exact_mod_cast hu1.trans (Nat.add_le_add_right hu2 _)
        _ ≤ r ^ (-(t + ε)) + C * r ^ (-(t + ε)) + C' * r ^ (-(t + ε)) := by
            gcongr
            · exact h2.trans (mul_le_mul_of_nonneg_left hr1 hC0)
            · exact h3.trans (mul_le_mul_of_nonneg_left hr2 hC'0)
        _ = (1 + C + C') * r ^ (-(t + ε)) := by ring
    · rw [ENNReal.ofReal_add ht0 hε'.le, ENNReal.ofReal_coe_nnreal]
  · refine (ubox_union_le (union_subset hA hCt) hWu).trans ?_
    refine max_le ((ubox_union_le hA hCt).trans (max_le ?_ ?_)) hWb.le
    · exact hAb.trans (ENNReal.ofReal_le_ofReal (hst.trans htu))
    · obtain ⟨C', hC'⟩ : ∃ C', ∀ r ∈ Ioo (0:ℝ) 1, (coverNum Ct r : ℝ) ≤ C' * r ^ (-t) := ⟨C, hC⟩
      exact (ubox_le_of_bound ht0 (eventually_Ioo.mono fun r hr => hC' r hr)).trans
        (ENNReal.ofReal_le_ofReal htu)

end
end Okamoto
