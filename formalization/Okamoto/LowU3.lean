import Okamoto.Low7
import Okamoto.LowU1
import Okamoto.LowU2
/-!
# Corollary 15: the grid labels inside the stopping cells

Inside the cell `A v [0,1)` of a stopping word the grid of mesh `s` and offset `b` cuts out the
images `A v [α_n, α_{n+1})` of a partition of `[0,1)` into consecutive intervals.  By the word
identity the joint masses of the first letter and a grid label on such an image are
`p_i (A_v col(α_n, α_{n+1}))_i = Σ_ℓ col_ℓ(α_n, α_{n+1}) · p_i (A_v e_ℓ)_i`, a mixture over the
seven states with weights summing to the column `m_ℓ`.  On `B[0,1]` only the letter `2`
occurs.  Conditioning on the cell and the state therefore gives
`Φ(grid masses) ≥ Σ_{v,ℓ} E(p m_ℓ (A_v e_ℓ)_0, q m_ℓ (A_v e_ℓ)_1, p m_ℓ (A_v e_ℓ)_2)`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys Golden
open scoped ENNReal

namespace Golden

lemma cd_add (x y : Col) (j : Fin 7) : cd (x + y) j = cd x j + cd y j := by
  fin_cases j <;> rfl

lemma cd_scale (t : ℝ) (x : Col) (j : Fin 7) : cd (scale t x) j = t * cd x j := by
  fin_cases j <;> rfl

lemma cd_sum (x : Fin 7 → Col) (j : Fin 7) : cd (∑ i, x i) j = ∑ i, cd (x i) j := by
  simp only [Fin.sum_univ_seven, cd_add]

/-- Every coordinate of `act w` is linear. -/
lemma act_cd_linear (p q : ℝ) (w : Word) (x : Col) (j : Fin 7) :
    cd (act p q w x) j = ∑ i, cd x i * cd (act p q w (unitC i)) j := by
  conv_lhs => rw [col_decomp x, act_sum', cd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_scale', cd_scale]

lemma col_sub (g : ℝ) (F : ℝ → ℝ) (x y : ℝ) (j : Fin 7) :
    cd (col g F x y) j = cd (col g F 0 y) j - cd (col g F 0 x) j := by
  fin_cases j <;> simp [col, cd] <;> ring

lemma col_nonneg {g p q : ℝ} {F : ℝ → ℝ} (hg : 0 < g) (f : FixedLaw g p q F) {x y : ℝ}
    (hxy : x ≤ y) (j : Fin 7) : 0 ≤ cd (col g F x y) j := by
  have hm := f.mono
  have h2 : 0 ≤ g ^ 2 := sq_nonneg g
  fin_cases j <;> simp only [col, cd] <;> simp
  · exact hm hxy
  · exact hm (by nlinarith)
  · exact hm (by linarith)
  · exact hm (by linarith)
  · exact hm (by nlinarith)
  · exact hm (by linarith)
  · exact hm (by nlinarith)

/-- The digit coordinate of a column. -/
def dig (d : Digit) : Fin 7 := Fin.castLE (by norm_num) d

lemma clamp_le_iff {u t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : max 0 (min 1 u) ≤ t ↔ u ≤ t := by
  constructor
  · intro h
    by_contra h'; push Not at h'
    rcases le_total u 1 with hu | hu
    · rw [min_eq_right hu, max_eq_right (by linarith)] at h; linarith
    · rw [min_eq_left hu, max_eq_right zero_le_one] at h; linarith
  · intro h
    exact max_le ht0 ((min_le_right _ _).trans h)

lemma lt_clamp_iff {u t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : t < max 0 (min 1 u) ↔ t < u := by
  rw [← not_le, ← not_le, clamp_le_iff ht0 ht1]

end Golden

open Golden

/-! ### Grid labels -/

lemma clab_eq_iff {s b y : ℝ} (hs : 0 < s) (hy : 0 ≤ y + b) (n : Fin (gK s + 1)) :
    clab s b y = n ↔ ((n : ℕ) = 0 ∨ (n : ℕ) * s - b ≤ y) ∧
      ((n : ℕ) = gK s ∨ y < ((n : ℕ) + 1) * s - b) := by
  have hk0 : 0 ≤ ⌊(y + b) / s⌋ := Int.floor_nonneg.mpr (div_nonneg hy hs.le)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌊(y + b) / s⌋ = k := ⟨_, (Int.toNat_of_nonneg hk0).symm⟩
  have e1 : (n : ℕ) * s - b ≤ y ↔ (n : ℕ) ≤ k := by
    rw [← Nat.cast_le (α := ℤ), ← hk, Int.le_floor, le_div_iff₀ hs]; push_cast
    constructor <;> intro h <;> linarith
  have e2 : y < ((n : ℕ) + 1) * s - b ↔ k < (n : ℕ) + 1 := by
    rw [← Nat.cast_lt (α := ℤ), ← hk]; push_cast
    rw [Int.floor_lt, div_lt_iff₀ hs]; push_cast; constructor <;> intro h <;> linarith
  rw [e1, e2, Fin.ext_iff]
  simp only [clab, hk, Int.toNat_natCast]
  have hn := n.isLt
  constructor
  · intro h
    rcases le_total k (gK s) with h1 | h1
    · rw [min_eq_left h1] at h; omega
    · rw [min_eq_right h1] at h; omega
  · rintro ⟨h1, h2⟩
    rcases le_total k (gK s) with h3 | h3
    · rw [min_eq_left h3]; omega
    · rw [min_eq_right h3]; omega

section grid
variable {g p : ℝ} (hg : 0 < g) (hgg : g ^ 2 + g = 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
variable {s b : ℝ} (hs : 0 < s) (hb : b ∈ Icc 0 s)

/-- Inverse of `t ↦ v(t)` scaled by `g`. -/
def psiv (g : ℝ) (v : Word) (y : ℝ) : ℝ := (y / g - point g v 0) / len g v

/-- The partition points of the cell of `v` cut out by the grid. -/
def alv (g s b : ℝ) (v : Word) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if gK s < n then 1 else max 0 (min 1 (psiv g v (n * s - b)))

omit hs hb in
lemma alv_mem (v : Word) (n : ℕ) : alv g s b v n ∈ Icc (0:ℝ) 1 := by
  unfold alv
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

include hg hs in
omit hb in
lemma alv_mono (v : Word) (n : ℕ) : alv g s b v n ≤ alv g s b v (n + 1) := by
  have hL := len_pos hg v
  unfold alv
  by_cases h0 : n = 0
  · simp only [h0, if_true]; exact (alv_mem (g := g) (s := s) (b := b) v 1).1
  by_cases h1 : gK s < n
  · simp only [h0, h1, if_false, if_true, show gK s < n + 1 by omega,
      show n + 1 ≠ 0 by omega]; rfl
  by_cases h2 : gK s < n + 1
  · simp only [h0, h1, h2, if_false, if_true, show n + 1 ≠ 0 by omega]
    exact max_le zero_le_one (min_le_left _ _)
  simp only [h0, h1, h2, if_false, show n + 1 ≠ 0 by omega]
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  unfold psiv
  refine div_le_div_of_nonneg_right ?_ hL.le
  have : (n : ℝ) * s - b ≤ ((n + 1 : ℕ) : ℝ) * s - b := by push_cast; nlinarith
  linarith [div_le_div_of_nonneg_right this hg.le]

lemma point_eq (v : Word) (t : ℝ) : point g v t = point g v 0 + len g v * t := by
  have := point_len g 0 t v; linarith

include hg hs hb in
/-- The grid label along a cell. -/
lemma clab_cell (v : Word) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hy : 0 ≤ g * point g v t)
    (n : Fin (gK s + 1)) :
    clab s b (g * point g v t) = n ↔ alv g s b v n ≤ t ∧ t < alv g s b v (n + 1) := by
  have hL := len_pos hg v
  rw [clab_eq_iff hs (by linarith [hb.1]) n]
  have hpe := point_eq (g := g) v t
  have key : ∀ c, c ≤ g * point g v t ↔ psiv g v c ≤ t := fun c => by
    unfold psiv; rw [div_le_iff₀ hL, hpe, sub_le_iff_le_add, div_le_iff₀ hg]
    constructor <;> intro h <;> nlinarith
  have key2 : ∀ c, g * point g v t < c ↔ t < psiv g v c := fun c => by
    rw [← not_le, ← not_le, key]
  have hn := n.isLt
  have A : ((n : ℕ) = 0 ∨ (n : ℕ) * s - b ≤ g * point g v t) ↔ alv g s b v n ≤ t := by
    by_cases h0 : (n : ℕ) = 0
    · simp only [h0, true_or, true_iff]; unfold alv; simp only [if_true]; exact ht.1
    · simp only [h0, false_or]
      unfold alv
      rw [if_neg h0, if_neg (by omega), clamp_le_iff ht.1 ht.2, key]
  have B : ((n : ℕ) = gK s ∨ g * point g v t < ((n : ℕ) + 1) * s - b) ↔
      t < alv g s b v (n + 1) := by
    by_cases hK : (n : ℕ) = gK s
    · simp only [hK, true_or, true_iff]; unfold alv
      rw [if_neg (by omega), if_pos (by omega)]; exact ht.2
    · simp only [hK, false_or]
      unfold alv
      rw [if_neg (by omega), if_neg (by omega), lt_clamp_iff ht.1 ht.2, key2]
      push_cast; rfl
  exact and_congr A B

include hg hgg in
lemma cellO_iff (m : ℕ) (v : Word) (hv : v ∈ (leavesL m).toFinset) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) : cellO g m y = some ⟨v, hv⟩ ↔ g * point g v 0 ≤ y ∧ y < g * point g v 1 := by
  have hv' := List.mem_toFinset.mp hv
  have hU := point_U hg hgg v zero_le_one le_rfl
  unfold cellO
  by_cases h : y < g
  · rw [if_pos h]
    simp only [Option.some.injEq, Subtype.mk.injEq]
    rw [cellW_iff hg hgg m v hv' (y / g) (div_nonneg hy0 hg.le) ((div_lt_one hg).mpr h),
      le_div_iff₀ hg, div_lt_iff₀ hg, mul_comm (point g v 0), mul_comm (point g v 1)]
  · rw [if_neg h]
    simp only [reduceCtorEq, false_iff, not_and, not_lt]
    intro _; push Not at h; nlinarith [hU.2]

include hg hgg hs hb in
/-- The joint event of a cell and a grid label is an interval. -/
lemma cell_grid_iff (m : ℕ) (v : Word) (hv : v ∈ (leavesL m).toFinset) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (n : Fin (gK s + 1)) :
    (cellO g m y = some ⟨v, hv⟩ ∧ clab s b y = n) ↔
      (g * point g v (alv g s b v n) ≤ y ∧ y < g * point g v (alv g s b v (n + 1))) := by
  have hL := len_pos hg v
  have hU0 := point_U hg hgg v le_rfl zero_le_one
  have hU1 := point_U hg hgg v zero_le_one le_rfl
  have ha0 := alv_mem (g := g) (s := s) (b := b) v n
  have ha1 := alv_mem (g := g) (s := s) (b := b) v (n + 1)
  rw [cellO_iff hg hgg m v hv hy0 hy1]
  set t := psiv g v y with ht
  have hyt : y = g * point g v t := by
    rw [point_eq, ht, psiv]; field_simp; ring
  have hgL : 0 < g * len g v := mul_pos hg hL
  have mono : ∀ a c : ℝ, (g * point g v a ≤ g * point g v c ↔ a ≤ c) := fun a c => by
    rw [point_eq, point_eq (v := v) c]
    constructor
    · intro h
      have : g * len g v * a ≤ g * len g v * c := by nlinarith
      exact le_of_mul_le_mul_left this hgL
    · intro h
      have := mul_le_mul_of_nonneg_left h hgL.le
      nlinarith
  have smono : ∀ a c : ℝ, (g * point g v a < g * point g v c ↔ a < c) := fun a c => by
    rw [← not_le, ← not_le, mono]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [hyt] at h1 h2 h3 ⊢
    have ht0 : 0 ≤ t := (mono 0 t).mp h1
    have ht1 : t < 1 := (smono t 1).mp h2
    obtain ⟨k1, k2⟩ := (clab_cell hg hs hb v ⟨ht0, ht1⟩ (by rw [← hyt]; exact hy0) n).mp h3
    exact ⟨(mono _ _).mpr k1, (smono _ _).mpr k2⟩
  · rintro ⟨h1, h2⟩
    rw [hyt] at h1 h2 ⊢
    have k1 : alv g s b v n ≤ t := (mono _ _).mp h1
    have k2 : t < alv g s b v (n + 1) := (smono _ _).mp h2
    have ht0 : 0 ≤ t := ha0.1.trans k1
    have ht1 : t < 1 := lt_of_lt_of_le k2 ha1.2
    refine ⟨⟨(mono _ _).mpr ht0, (smono _ _).mpr ht1⟩, ?_⟩
    exact (clab_cell hg hs hb v ⟨ht0, ht1⟩ (by rw [← hyt]; exact hy0) n).mpr ⟨k1, k2⟩

/-! ### Letter masses of a subinterval -/

section letters
variable {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1)
include hg hgg hp0 hp1 ha hac hc

lemma letter_mass0 :
    (gsys hg hgg hp0 hp1).nu.real {x | g * a ≤ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 0) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 0) * x ∧ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 0) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 0) * x < g * c} =
      Gcdf hg hgg hp0 hp1 c - Gcdf hg hgg hp0 hp1 a := by
  rw [u0, l0, ← gsys_Ico hg hgg hp0 hp1 hac]
  congr 1; ext x
  simp only [mem_ofPred_eq, mem_Ico, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨le_of_mul_le_mul_left h1 hg, lt_of_mul_lt_mul_left h2 hg.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_le_mul_of_nonneg_left h1 hg.le, mul_lt_mul_of_pos_left h2 hg⟩

lemma letter_mass1 :
    (gsys hg hgg hp0 hp1).nu.real {x | g * a ≤ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 1) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 1) * x ∧ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 1) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 1) * x < g * c} =
      Gcdf hg hgg hp0 hp1 ((g + 2) * c - (g + 1)) - Gcdf hg hgg hp0 hp1 ((g + 2) * a - (g + 1)) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hinv : (g + 2) * g ^ 2 = 1 := by nlinarith
  rw [u1, l1]
  have hab : (1 - c) / g ^ 2 ≤ (1 - a) / g ^ 2 := div_le_div_of_nonneg_right (by linarith) hg2.le
  have hs := (Gcdf_fixed hg hgg hp0 hp1).symm
  have e : ∀ t, (1 - t) / g ^ 2 = 1 - ((g + 2) * t - (g + 1)) := fun t => by
    field_simp; linear_combination (t - 1) * hinv
  have hcol : Gcdf hg hgg hp0 hp1 ((1 - a) / g ^ 2) - Gcdf hg hgg hp0 hp1 ((1 - c) / g ^ 2) =
      Gcdf hg hgg hp0 hp1 ((g + 2) * c - (g + 1)) - Gcdf hg hgg hp0 hp1 ((g + 2) * a - (g + 1)) := by
    rw [e, e, hs, hs]; ring
  rw [← hcol, ← gsys_Ioc hg hgg hp0 hp1 hab]
  congr 1; ext x
  simp only [mem_ofPred_eq, mem_Ioc]
  have hcube : 1 - 2 * g = -(g * g ^ 2) := by nlinarith
  rw [hcube, div_lt_iff₀ hg2, le_div_iff₀ hg2]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : g * (1 - c) < g * (g ^ 2 * x) := by linarith
      nlinarith [lt_of_mul_lt_mul_left this hg.le]
    · have : g * (g ^ 2 * x) ≤ g * (1 - a) := by linarith
      nlinarith [le_of_mul_le_mul_left this hg]
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hg.le; nlinarith
    · have := mul_lt_mul_of_pos_left h1 hg; nlinarith

lemma letter_mass2 :
    (gsys hg hgg hp0 hp1).nu.real {x | g * a ≤ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 2) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 2) * x ∧ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 2) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 2) * x < g * c} =
      Gcdf hg hgg hp0 hp1 (c - g) - Gcdf hg hgg hp0 hp1 (a - g) := by
  rw [u2, l2, ← gsys_Ico hg hgg hp0 hp1 (by linarith : a - g ≤ c - g)]
  congr 1; ext x
  simp only [mem_ofPred_eq, mem_Ico]
  have e : 1 - g = g * g := by nlinarith
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    have k1 : g * (a - g) ≤ g * x := by linarith
    have k2 : g * x < g * (c - g) := by linarith
    exact ⟨le_of_mul_le_mul_left k1 hg, lt_of_mul_lt_mul_left k2 hg.le⟩
  · rintro ⟨h1, h2⟩
    have k1 := mul_le_mul_of_nonneg_left h1 hg.le
    have k2 := mul_lt_mul_of_pos_left h2 hg
    constructor <;> linarith

/-- **Letter masses of a subinterval of `A[0,1]`.** -/
lemma letter_mass (d : Digit) :
    (gsys hg hgg hp0 hp1).nu.real {x | g * a ≤ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 d) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 d) * x ∧ (gsys hg hgg hp0 hp1).u (dl hp0 hp1 d) +
      (gsys hg hgg hp0 hp1).l (dl hp0 hp1 d) * x < g * c} =
      cd (col g (Gcdf hg hgg hp0 hp1) a c) (dig d) := by
  fin_cases d
  · exact letter_mass0 hg hgg hp0 hp1 ha hac hc
  · exact letter_mass1 hg hgg hp0 hp1 ha hac hc
  · exact letter_mass2 hg hgg hp0 hp1 ha hac hc

end letters

end grid
end
end Okamoto
