import Okamoto.MeasG1
import Okamoto.BlockSys
/-!
# Theorem 13: the ternary coding and the graph measure

For a law `P` on blocks of `N` digits, independent blocks (of positive probability) are
coded by the point `x` whose ternary digits are the concatenated blocks. The graph
measure is the image of this law under `ω ↦ (x, f_a(x))`. The horizontal coordinate is
the output of the affine system with maps `x ↦ H_W x`, and `f_a(x)` is the output `T` of
the block system.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

variable {a : ℝ} {N : ℕ}

lemma H_aff (w : Block) (x : ℝ) : H w 0 + mesh w.length * x = H w x := by
  rw [H_eq, H_eq]; ring

lemma mesh_mul (m n : ℕ) : mesh (m * n) = mesh n ^ m := by
  unfold mesh; rw [one_div_pow, ← pow_mul, mul_comm]

/-- The horizontal block system, with maps `x ↦ H_W x`. -/
def horSys (hN : 1 ≤ N) (P : (Fin N → Digit) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (h1 : ∑ ω, P ω = 1) : AffSys (BAlph P) where
  u ω := H (List.ofFn ω.1) 0
  l _ := mesh N
  p ω := P ω.1
  l_ne _ := (mesh_pos N).ne'
  l_lt _ := by
    rw [abs_of_pos (mesh_pos N)]; unfold mesh
    rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)
  maps ω x hx := by
    have h := H_mem (List.ofFn ω.1) hx
    rwa [← H_aff, List.length_ofFn] at h
  p_pos ω := pos_BAlph ω
  p_sum := by
    have := sum_BAlph hP (fun _ => 1)
    simp only [mul_one] at this
    rw [this, h1]

variable (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)

lemma horSys_map (L : List (BAlph P)) (x : ℝ) :
    (horSys hN P hP h1).trn L + (horSys hN P hP h1).slp L * x = H (bflat L) x := by
  induction L generalizing x with
  | nil => simp [AffSys.trn, AffSys.slp, bflat, H]
  | cons ω L ih =>
    simp only [AffSys.trn, AffSys.slp, bflat_cons, H_append]
    rw [← ih, ← H_aff (List.ofFn ω.1), List.length_ofFn]
    simp only [horSys]; ring

lemma horSys_trn (L : List (BAlph P)) : (horSys hN P hP h1).trn L = H (bflat L) 0 := by
  rw [← horSys_map hN hP h1 L 0, mul_zero, add_zero]

lemma horSys_slp (L : List (BAlph P)) : (horSys hN P hP h1).slp L = mesh (L.length * N) := by
  have e1 := horSys_map hN hP h1 L 1
  have e0 := horSys_map hN hP h1 L 0
  rw [H_eq, length_bflat] at e1 e0
  linarith

/-- The ternary coding of a sequence of blocks. -/
def tcode (ω : ℕ → BAlph P) : ℝ := limUnder atTop fun n => H (bflat (pre ω n)) 0

lemma tcode_eq [Nonempty (BAlph P)] (ω : ℕ → BAlph P) : tcode ω = (horSys hN P hP h1).Tout ω := by
  unfold tcode AffSys.Tout
  simp_rw [horSys_trn hN hP h1]

/-- The vertical output is `f_a` of the horizontal output. -/
theorem fn_tcode [Nonempty (BAlph P)] (ω : ℕ → BAlph P) :
    fn a (tcode ω) = (blockSys ha12 ha1 hN P hP h1).Tout ω := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  set Hs := horSys hN P hP h1
  have ha0 : 0 < a := by linarith
  have key : ∀ n, |fn a (tcode ω) - Bs.trn (pre ω n)| ≤ Bs.rmax ^ n := by
    intro n
    have hT := Hs.Tout_eq ω n
    rw [horSys_map] at hT
    have hy := Hs.Tout_mem (sh n ω)
    rw [tcode_eq hN hP h1, hT, fn_word ha0 ha1 _ hy, V_affine, trn_blockSys, ← slp_blockSys ha12 ha1 hN hP h1]
    rw [add_sub_cancel_left, abs_mul]
    have hf := fn_mem ha0 ha1 hy
    calc |Bs.slp (pre ω n)| * |fn a (Hs.Tout (sh n ω))| ≤ Bs.rmax ^ n * 1 :=
          mul_le_mul (Bs.abs_slp_pre ω n) (by rw [abs_of_nonneg hf.1]; exact hf.2) (abs_nonneg _)
            (pow_nonneg Bs.rmax_nonneg n)
      _ = _ := mul_one _
  have ht : Tendsto (fun n => Bs.trn (pre ω n)) atTop (𝓝 (fn a (tcode ω))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one Bs.rmax_nonneg Bs.rmax_lt_one)
    rw [Real.dist_eq, abs_sub_comm]; exact key n
  exact tendsto_nhds_unique ht (Bs.tendsto_Tout ω)

/-- The sampled point of the graph. -/
def gpt (ω : ℕ → BAlph P) : ℝ × ℝ := (tcode ω, fn a (tcode ω))

lemma gpt_eq [Nonempty (BAlph P)] :
    (gpt (a := a) : (ℕ → BAlph P) → ℝ × ℝ) =
      fun ω => ((horSys hN P hP h1).Tout ω, (blockSys ha12 ha1 hN P hP h1).Tout ω) := by
  funext ω
  rw [gpt, fn_tcode ha12 ha1 hN hP h1, tcode_eq hN hP h1]

include ha12 ha1 hN hP h1 in
lemma measurable_gpt [Nonempty (BAlph P)] : Measurable (gpt (a := a) : (ℕ → BAlph P) → ℝ × ℝ) := by
  rw [gpt_eq ha12 ha1 hN hP h1]
  exact (horSys hN P hP h1).measurable_Tout.prodMk (blockSys ha12 ha1 hN P hP h1).measurable_Tout

/-- **The graph measure**: independent `N`-blocks of law `P`, ternary coding, then
`x ↦ (x, f_a(x))`. -/
def gmeas : Measure (ℝ × ℝ) :=
  haveI := nonempty_BAlph h1
  (blockSys ha12 ha1 hN P hP h1).seqM.map (gpt (a := a))

lemma seqM_horSys [Nonempty (BAlph P)] :
    (horSys hN P hP h1).seqM = (blockSys ha12 ha1 hN P hP h1).seqM := rfl

end
end Okamoto
