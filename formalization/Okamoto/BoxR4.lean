import Okamoto.BoxR3
/-!
# Theorem 20: all-left columns of the graph

The all-left column of depth `k` is `col a k = L^k(G_a)` with `L(x,y) = (x/3, a y)`.  For
`1/2 < a < 1`, `Z = 4a-1` and `k ≤ n`, its covering number at the mesh `3^{-n}` satisfies
`3^n a^k Z^{n-k} / 3 ≤ N ≤ 4 · 3^n a^k Z^{n-k}` (the oscillation count of the box
dimension, applied to rectangles).  Choosing the depth `k(n) = min(n, ⌈τ_v n⌉ + ⌊√n⌋)` with
`τ_v = (B - v) log 3 / log(Z/a)` gives covering numbers `3^{vn}` up to subexponential
factors, for every `1 ≤ v ≤ B = dim_B G_a`.  The abstract family of `BoxR3` then produces
countable compact pieces of the graph with lower box dimension `v`, and sparse ones with upper
box dimension `v`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Packaging the abstract family -/

/-- **Countable sets with prescribed box exponents**, from a nested family of pieces. -/
theorem family_pack {S : ℕ → Set Plane} (hU : ∀ n, S n ⊆ USq) (hS0 : ∀ n, (0:Plane) ∈ S n)
    (hanti : Antitone S) {v C : ℝ} (hv : 0 < v)
    (hup : ∀ n, (coverNum (S n) (mesh n) : ℝ) ≤ C * ((3:ℝ) ^ v) ^ n)
    (hlow : ∀ ε > 0, ∀ᶠ n in atTop, 4 * ((3:ℝ) ^ (v - ε)) ^ n ≤ coverNum (S n) (mesh n))
    {ρ : ℕ → ℝ} (hsq : ∀ n, S n ⊆ square 0 0 (ρ n)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∃ Ct Wu : Set Plane, Ct ⊆ insert 0 (⋃ n, S n) ∧ Wu ⊆ insert 0 (⋃ n, S n) ∧
      Ct ⊆ USq ∧ Wu ⊆ USq ∧ IsCompact (Prod.fst '' Ct) ∧ IsCompact (Prod.fst '' Wu) ∧
      Ct.Countable ∧ Wu.Countable ∧
      (∃ C' : ℝ, ∀ r ∈ Ioo (0:ℝ) 1, (coverNum Ct r : ℝ) ≤ C' * r ^ (-v)) ∧
      ENNReal.ofReal v ≤ lbox Ct ∧ ubox Wu = ENNReal.ofReal v ∧
      (∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∃ᶠ r in 𝓝[>] (0:ℝ), (coverNum Wu r : ℝ) ≤ C' * r ^ (-ε)) := by
  obtain ⟨ns, hns, hnsi, hρns⟩ := exists_sparse hρ
  have hsub : ∀ n, (sepF hU n : Set Plane) ⊆ S n := sepF_sub hU
  have hUs : sepU hU ⊆ insert 0 (⋃ n, S n) := by
    rintro z (rfl | hz)
    · exact mem_insert _ _
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨n, hsub n hn⟩)
  refine ⟨sepU hU, sepW hU ns, hUs, (sepW_sub hU ns).trans hUs, sepU_usq hU, sepW_usq hU ns,
    isCompact_fst_insert hρ fun n => (hsub n).trans (hsq n),
    isCompact_fst_insert (hρ.comp hns.tendsto_atTop) fun i => (hsub _).trans (hsq _),
    sepU_countable hU, sepW_countable hU ns, sepU_upper hU hS0 hanti hv hup,
    lbox_sepU hU hS0 hanti hv hlow, ?_, fun ε hε => ⟨C + 1, sepW_small hU hanti hv hup hsq hns
      hnsi hρns ε hε⟩⟩
  exact le_antisymm ((ubox_mono (sepW_sub hU ns) (sepU_usq hU)).trans
    (ubox_sepU hU hS0 hanti hv hup)) (le_ubox_sepW hU hv hns hlow)

/-! ### Columns -/

variable {a : ℝ}

lemma pow_eq_exp {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ n = exp (n * log x) := by
  rw [exp_nat_mul, exp_log hx]

lemma mesh_sub {k n : ℕ} (hkn : k ≤ n) : mesh (n - k) = 3 ^ k * mesh n := by
  unfold mesh
  rw [pow_sub₀ _ (by norm_num) hkn]; field_simp

/-- Rectangles of width `3^{-m}` and height `h` covering the graph. -/
theorem rects_lower (ha : 1/2 < a) (ha1 : a < 1) (m : ℕ) {h : ℝ} (hh : 0 ≤ h)
    {ι : Type} [Fintype ι] (p : ι → Plane)
    (hc : graph a ⊆ ⋃ i, Icc (p i).1 ((p i).1 + mesh m) ×ˢ Icc (p i).2 ((p i).2 + h)) :
    (4*a-1)^m ≤ 3 * (Fintype.card ι : ℝ) * h := by
  classical
  have ha0 : 0 < a := by linarith
  let S := fun w => Finset.univ.filter (fun i => touches m (p i).1 w)
  have hc' (w : Block) (hw : w ∈ words m) : scale a w ≤ ((S w).card:ℝ) * h := by
    apply interval_cost _ (fun i => (p i).2) (y := low a w) hh
    intro y hy
    rw [← cylinder_range ha0 ha1] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hc ⟨H w t, H_mem w ht, rfl⟩)
    obtain ⟨hp, hq⟩ := hj.1
    obtain ⟨h1, h2⟩ := col_H hw ht
    have hj' : j ∈ S w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hq, hp.trans h2⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj', hj.2⟩⟩
  have hb : (∑ w ∈ words m, (S w).card) ≤ 3 * Fintype.card ι := by
    calc
      _ = ∑ i : ι, (columns m (p i).1).card := by
        simp only [S, columns, Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _i : ι, 3 := Finset.sum_le_sum (fun i _ => columns_le _ _)
      _ = _ := by simp [mul_comm]
  have hsum := Finset.sum_le_sum hc'
  rw [total_scale ha, ← Finset.sum_mul, ← Nat.cast_sum] at hsum
  calc (4*a-1)^m ≤ ((∑ w ∈ words m, (S w).card : ℕ) : ℝ) * h := hsum
    _ ≤ ((3 * Fintype.card ι : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hh
    _ = _ := by push_cast; ring

/-- The all-left column of depth `k`. -/
def col (a : ℝ) (k : ℕ) : Set Plane := Lmap a k '' graph a

lemma Lmap_add (j k : ℕ) (p : Plane) : Lmap a (k + j) p = Lmap a k (Lmap a j p) := by
  simp only [Lmap, pow_add]; ext <;> simp only <;> field_simp <;> ring

lemma col_sub_graph (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) : col a k ⊆ graph a := by
  unfold col
  rw [show graph a = Gs a I from rfl, ← Gs_scale ha0 ha1 k subset_rfl]
  refine Gs_sub_graph ?_
  rintro _ ⟨x, hx, rfl⟩
  have h3 : (1:ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨div_nonneg hx.1 (by positivity), (div_le_self (by linarith [hx.1]) h3).trans hx.2⟩

lemma zero_mem_col (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) : (0:Plane) ∈ col a k :=
  ⟨(0, fn a 0), ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by simp [Lmap, fn_zero ha0 ha1]⟩

lemma col_anti (ha0 : 0 < a) (ha1 : a < 1) : Antitone (col a) := by
  intro k k' hkk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkk
  rintro _ ⟨z, hz, rfl⟩
  rw [Lmap_add]
  exact ⟨Lmap a j z, col_sub_graph ha0 ha1 j ⟨z, hz, rfl⟩, rfl⟩

lemma col_sq (ha13 : 1/3 ≤ a) (ha1 : a < 1) (k : ℕ) : col a k ⊆ square 0 0 (a ^ k) := by
  have ha0 : 0 < a := by linarith
  rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
  have hy := fn_mem ha0 ha1 hx
  have h3 : (1/3:ℝ) ^ k ≤ a ^ k := pow_le_pow_left₀ (by norm_num) ha13 k
  have hak : 0 < a ^ k := pow_pos ha0 k
  simp only [Lmap, square, zero_add, mem_prod, mem_Icc]
  refine ⟨⟨div_nonneg hx.1 (by positivity), ?_⟩, ⟨mul_nonneg hak.le hy.1, ?_⟩⟩
  · calc x / 3 ^ k ≤ 1 / 3 ^ k := div_le_div_of_nonneg_right hx.2 (by positivity)
      _ = (1/3:ℝ) ^ k := by rw [one_div_pow]
      _ ≤ a ^ k := h3
  · exact mul_le_of_le_one_right hak.le hy.2

lemma col_usq (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) : col a k ⊆ USq :=
  (col_sub_graph ha0 ha1 k).trans (graph_sub_usq ha0 ha1)

/-- **Upper count for a column.** -/
theorem col_upper (ha12 : 1/2 < a) (ha1 : a < 1) {k n : ℕ} (hkn : k ≤ n) :
    (coverNum (col a k) (mesh n) : ℝ) ≤ 4 * (3 ^ n * a ^ k * (4*a-1) ^ (n-k)) := by
  classical
  have ha0 : 0 < a := by linarith
  have hak : 0 < a ^ k := pow_pos ha0 k
  have hrect : ∀ i : Cells a (n-k), ∃ t : Finset Plane, (t.card : ℝ) ≤ (3*a)^k + 1 ∧
      Lmap a k '' cell a (n-k) i ⊆ ⋃ p ∈ t, square p.1 p.2 (mesh n) := by
    intro i
    set o := origin a (n-k) i
    obtain ⟨t, htc, ht⟩ := cover_rect (x0 := o.1 / 3^k) (w := mesh n)
      (c := a^k * o.2) (d := a^k * o.2 + a^k * mesh (n-k)) (mesh_pos n) le_rfl
      (by have := mesh_pos (n-k); nlinarith)
    refine ⟨t, htc.trans (le_of_eq ?_), ?_⟩
    · rw [add_sub_cancel_left, mesh_sub hkn, mul_pow]; field_simp [(mesh_pos n).ne']
    · rintro _ ⟨z, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      refine ht ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Lmap]
      · exact div_le_div_of_nonneg_right h1 (by positivity)
      · rw [show o.1 / 3 ^ k + mesh n = (o.1 + mesh (n-k)) / 3^k by
          rw [mesh_sub hkn]; field_simp]
        exact div_le_div_of_nonneg_right h2 (by positivity)
      · exact mul_le_mul_of_nonneg_left h3 hak.le
      · rw [← mul_add]; exact mul_le_mul_of_nonneg_left h4 hak.le
  choose T hT1 hT2 using hrect
  have hcov : col a k ⊆ ⋃ p ∈ Finset.univ.biUnion T, square p.1 p.2 (mesh n) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (graph_cover ha0 ha1 (n-k) hz)
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hT2 i ⟨z, hi, rfl⟩)
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩, hzp⟩
  have h3a : (1:ℝ) ≤ (3*a)^k := one_le_pow₀ (by linarith)
  have hZ4 : 0 < 4*a-1 := by linarith
  have hcells := cells_bound ha12 (n-k)
  calc (coverNum (col a k) (mesh n) : ℝ) ≤ (Finset.univ.biUnion T).card := by
        exact_mod_cast coverNum_le _ hcov
    _ ≤ ∑ i, ((T i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Cells a (n-k), ((3*a)^k + 1) := Finset.sum_le_sum fun i _ => hT1 i
    _ = Fintype.card (Cells a (n-k)) * ((3*a)^k + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2*(3*(4*a-1))^(n-k)) * (2 * (3*a)^k) :=
        mul_le_mul hcells (by linarith) (by positivity) (by positivity)
    _ = 4 * (3 ^ (n-k) * 3 ^ k * a ^ k * (4*a-1) ^ (n-k)) := by rw [mul_pow, mul_pow]; ring
    _ = 4 * (3 ^ n * a ^ k * (4*a-1) ^ (n-k)) := by rw [← pow_add, Nat.sub_add_cancel hkn]

/-- **Lower count for a column.** -/
theorem col_lower (ha12 : 1/2 < a) (ha1 : a < 1) {k n : ℕ} (hkn : k ≤ n) :
    3 ^ n * a ^ k * (4*a-1) ^ (n-k) ≤ 3 * (coverNum (col a k) (mesh n) : ℝ) := by
  classical
  have ha0 : 0 < a := by linarith
  have hak : 0 < a ^ k := pow_pos ha0 k
  obtain ⟨t0, ht0⟩ := usq_cov (col_usq ha0 ha1 k) (mesh_pos n)
  obtain ⟨T, hTc, hT⟩ := exists_cover_of_coverNum t0 ht0
  set p : ↥(T : Set Plane) → Plane := fun q => (3 ^ k * q.1.1, q.1.2 / a ^ k)
  have hc : graph a ⊆ ⋃ q : ↥(T : Set Plane),
      Icc (p q).1 ((p q).1 + mesh (n-k)) ×ˢ Icc (p q).2 ((p q).2 + mesh n / a ^ k) := by
    intro z hz
    obtain ⟨q, hq, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩ := mem_iUnion₂.mp (hT ⟨z, hz, rfl⟩)
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [p, Lmap] at *
    · rw [le_div_iff₀ (by positivity)] at h1; linarith
    · rw [div_le_iff₀ (by positivity)] at h2; rw [mesh_sub hkn]; linarith
    · rw [div_le_iff₀ hak]; linarith
    · rw [← add_div, le_div_iff₀ hak]; linarith
  have hr := rects_lower ha12 ha1 (n-k) (div_nonneg (mesh_pos n).le hak.le) p hc
  have hcard : (Fintype.card (T : Set Plane) : ℝ) ≤ coverNum (col a k) (mesh n) := by
    have e : Fintype.card ↥(T : Set Plane) = T.card := by simp
    rw [e]; exact_mod_cast hTc
  have h3n : (3:ℝ) ^ n * mesh n = 1 := by unfold mesh; field_simp
  calc 3 ^ n * a ^ k * (4*a-1) ^ (n-k)
      ≤ 3 ^ n * a ^ k * (3 * Fintype.card (T : Set Plane) * (mesh n / a ^ k)) := by gcongr
    _ = 3 * Fintype.card (T : Set Plane) * (3 ^ n * mesh n) := by field_simp
    _ ≤ 3 * coverNum (col a k) (mesh n) := by rw [h3n, mul_one]; linarith

lemma col_exp (ha12 : 1/2 < a) {k n : ℕ} (hkn : k ≤ n) :
    (3:ℝ) ^ n * a ^ k * (4*a-1) ^ (n-k) =
      exp (n * (boxD a * log 3) - k * log ((4*a-1)/a)) := by
  have ha0 : 0 < a := by linarith
  have hZ : 0 < 4*a-1 := by linarith
  rw [pow_eq_exp (by norm_num), pow_eq_exp ha0, pow_eq_exp hZ, ← exp_add, ← exp_add,
    Nat.cast_sub hkn, log_div hZ.ne' ha0.ne', boxD]
  congr 1
  have : log 3 ≠ 0 := (log_pos (by norm_num)).ne'
  field_simp
  ring

/-- **Countable graph pieces with prescribed box exponents** `1 ≤ v ≤ B`. -/
theorem graph_family (ha12 : 1/2 < a) (ha1 : a < 1) {v : ℝ} (hv1 : 1 ≤ v) (hvB : v ≤ boxD a) :
    ∃ Ct Wu : Set Plane, Ct ⊆ graph a ∧ Wu ⊆ graph a ∧
      IsCompact (Prod.fst '' Ct) ∧ IsCompact (Prod.fst '' Wu) ∧
      Ct.Countable ∧ Wu.Countable ∧
      (∃ C' : ℝ, ∀ r ∈ Ioo (0:ℝ) 1, (coverNum Ct r : ℝ) ≤ C' * r ^ (-v)) ∧
      ENNReal.ofReal v ≤ lbox Ct ∧ ubox Wu = ENNReal.ofReal v ∧
      (∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∃ᶠ r in 𝓝[>] (0:ℝ), (coverNum Wu r : ℝ) ≤ C' * r ^ (-ε)) := by
  have ha0 : 0 < a := by linarith
  set Z := 4*a-1
  have hZ : 0 < Z := by simp only [Z]; linarith
  set L := log (Z/a)
  have hL : 0 < L := log_pos (by rw [one_lt_div ha0]; simp only [Z]; linarith)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hB : boxD a * log 3 = log 3 + log Z := by
    simp only [boxD, Z]; field_simp
  set τ := (boxD a - v) * log 3 / L
  have hτ0 : 0 ≤ τ := div_nonneg (mul_nonneg (by linarith) hl3.le) hL.le
  have hτL : τ * L = (boxD a - v) * log 3 := by simp only [τ]; field_simp
  have hτ1 : τ ≤ 1 := by
    rw [div_le_one hL]
    have hla : log a < 0 := log_neg ha0 ha1
    have : L = log Z - log a := log_div hZ.ne' ha0.ne'
    nlinarith
  set S := fun n => col a (kdep τ n)
  have hU : ∀ n, S n ⊆ USq := fun n => col_usq ha0 ha1 _
  have hS0 : ∀ n, (0:Plane) ∈ S n := fun n => zero_mem_col ha0 ha1 _
  have hanti : Antitone S := (col_anti ha0 ha1).comp_monotone (kdep_mono hτ0)
  have hexp : ∀ n, (3:ℝ) ^ n * a ^ kdep τ n * Z ^ (n - kdep τ n) =
      exp (n * (boxD a * log 3) - kdep τ n * L) := fun n => col_exp ha12 (kdep_le τ n)
  have hup : ∀ n, (coverNum (S n) (mesh n) : ℝ) ≤ 4 * ((3:ℝ) ^ v) ^ n := by
    intro n
    refine (col_upper ha12 ha1 (kdep_le τ n)).trans ?_
    rw [hexp, rpow_def_of_pos (by norm_num), ← exp_nat_mul]
    gcongr
    have hk := le_kdep hτ1 n
    nlinarith
  have hlow : ∀ ε > 0, ∀ᶠ n in atTop, 4 * ((3:ℝ) ^ (v - ε)) ^ n ≤ coverNum (S n) (mesh n) := by
    intro ε hε
    filter_upwards [subexp (L := L) (B := log 12) (ε := ε * log 3) hL.le (by positivity)]
      with n hn
    have hcl := col_lower ha12 ha1 (kdep_le τ n)
    rw [hexp] at hcl
    have hk := kdep_le' hτ0 n
    have key : 12 * ((3:ℝ) ^ (v - ε)) ^ n ≤ exp (n * (boxD a * log 3) - kdep τ n * L) := by
      rw [rpow_def_of_pos (by norm_num), ← exp_nat_mul,
        show (12:ℝ) = exp (log 12) from (exp_log (by norm_num)).symm, ← exp_add]
      gcongr
      nlinarith
    linarith
  have hsq : ∀ n, S n ⊆ square 0 0 (a ^ kdep τ n) := fun n => col_sq (by linarith) ha1 _
  have hρ : Tendsto (fun n => a ^ kdep τ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).comp (kdep_tendsto τ)
  obtain ⟨Ct, Wu, hC1, hW1, -, -, hC3, hW3, hrest⟩ :=
    family_pack hU hS0 hanti (by linarith) hup hlow hsq hρ
  have hsg : insert 0 (⋃ n, S n) ⊆ graph a := by
    rintro z (rfl | hz)
    · exact col_sub_graph ha0 ha1 0 (zero_mem_col ha0 ha1 0)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz; exact col_sub_graph ha0 ha1 _ hn
  exact ⟨Ct, Wu, hC1.trans hsg, hW1.trans hsg, hC3, hW3, hrest⟩

end
end Okamoto
