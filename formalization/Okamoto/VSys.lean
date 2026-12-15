import Okamoto.BlockSys
/-!
# Block systems for every parameter `a ≠ 1/2`

The vertical block system of a law on `N`-blocks is an affine system for every
`0 < a < 1` with `a ≠ 1/2`. For `a > 1/2` it is the block system used before.
-/
namespace Okamoto
noncomputable section
open Real Finset Filter Info

variable {a : ℝ} {N : ℕ}

lemma abs_sl' (w : Block) : |sl a w| = scale a w := by
  induction w with
  | nil => simp [sl, scale]
  | cons i w ih => rw [sl, scale, abs_mul, ih]

lemma scale_le_rho (ha : 0 < a) (w : Block) : scale a w ≤ rho a ^ w.length := by
  induction w with
  | nil => simp [scale]
  | cons i w ih =>
    rw [scale, List.length_cons, pow_succ']
    have hr : 0 ≤ rho a := le_trans ha.le (le_max_left _ _)
    refine mul_le_mul ?_ ih (scale_nonneg a w) hr
    unfold coeff rho
    split_ifs
    · exact le_max_right _ _
    · rw [abs_of_pos ha]; exact le_max_left _ _

/-- The vertical block system for `0 < a < 1`, `a ≠ 1/2`. -/
def vsys (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (hN : 1 ≤ N) (P : (Fin N → Digit) → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) : AffSys (BAlph P) where
  u ω := V a (List.ofFn ω.1) 0
  l ω := sl a (List.ofFn ω.1)
  p ω := P ω.1
  l_ne _ := sl_ne ha0 hh _
  l_lt ω := by
    rw [abs_sl']
    refine (scale_le_rho ha0 _).trans_lt ?_
    rw [List.length_ofFn]
    exact pow_lt_one₀ (le_trans ha0.le (le_max_left _ _)) (rho_lt ha0 ha1) (by omega)
  maps ω x hx := by rw [← V_affine]; exact V_mem ha0 ha1 _ hx
  p_pos ω := pos_BAlph ω
  p_sum := by
    have := sum_BAlph hP (fun _ => 1)
    simp only [mul_one] at this
    rw [this, h1]

variable (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)

lemma trn_vsys (L : List (BAlph P)) :
    (vsys ha0 ha1 hh hN P hP h1).trn L = V a (bflat L) 0 := by
  induction L with
  | nil => simp [AffSys.trn, bflat, V]
  | cons ω L ih =>
    rw [AffSys.trn, ih, bflat_cons, V_append]
    simp only [vsys]
    rw [← V_affine]

lemma slp_vsys (L : List (BAlph P)) :
    (vsys ha0 ha1 hh hN P hP h1).slp L = sl a (bflat L) := by
  induction L with
  | nil => simp [AffSys.slp, bflat, sl]
  | cons ω L ih =>
    rw [AffSys.slp, ih, bflat_cons, sl_append]
    rfl

lemma ent_vsys_id : ent (vsys ha0 ha1 hh hN P hP h1).p id = ent P id := by
  rw [ent_id_eq, ent_id_eq]
  simp only [vsys]
  rw [Finset.sum_coe_sort (bsupp P) (fun ω => negMulLog (P ω))]
  refine sum_subset (subset_univ _) fun ω _ h => ?_
  have : P ω = 0 := le_antisymm (not_lt.mp fun h' => h (mem_bsupp.mpr h')) (hP ω)
  rw [this, negMulLog_zero]

/-- For `a > 1/2` the system is the block system. -/
lemma blockSys_eq_vsys (ha12 : 1/2 < a) :
    blockSys ha12 ha1 hN P hP h1 =
      vsys (by linarith) ha1 (by intro h; linarith) hN P hP h1 := rfl

end
end Okamoto
