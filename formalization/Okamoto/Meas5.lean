import Okamoto.Meas4
/-!
# Predicting a word from the cell of its output

Given a grid cell `[zδ, (z+1)δ)` containing an output, we predict the letters of
the word that produced it one at a time, each from the label of the height
obtained by inverting the previous letters at the left end of the cell.  The
predicted probabilities form a probability distribution on words of each length.
Along the actual word, as long as the cell is small compared with the contraction
of the word, each prediction cost is bounded by the window cost `Fpred`.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- Predicted probability of a word, starting from the height `x`. -/
def Qx (q : ℤ → ι → ℝ) (s b : ℝ) : ℝ → List ι → ℝ
  | _, [] => 1
  | x, i :: w => q ⌊(x + b) / s⌋ i * Qx q s b ((x - S.u i) / S.l i) w

lemma sum_fin_succ {β : Type*} [AddCommMonoid β] (k : ℕ) (f : List ι → β) :
    ∑ w : Fin (k + 1) → ι, f (List.ofFn w) = ∑ i, ∑ w : Fin k → ι, f (i :: List.ofFn w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, List.ofFn_succ]

theorem Qx_sum {q : ℤ → ι → ℝ} (hq : ∀ z, ∑ i, q z i = 1) (s b x : ℝ) (k : ℕ) :
    ∑ w : Fin k → ι, S.Qx q s b x (List.ofFn w) = 1 := by
  induction k generalizing x with
  | zero => simp [Qx]
  | succ k ih =>
    rw [sum_fin_succ]
    simp only [Qx]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact hq _

lemma Qx_pos {q : ℤ → ι → ℝ} (hq : ∀ z i, 0 < q z i) (s b x : ℝ) (w : List ι) :
    0 < S.Qx q s b x w := by
  induction w generalizing x with
  | nil => simp [Qx]
  | cons i w ih => exact mul_pos (hq _ _) (ih _)

/-- Heights obtained by inverting the first `i` letters. -/
def xinv (ω : ℕ → ι) (x : ℝ) (i : ℕ) : ℝ := (x - S.trn (pre ω i)) / S.slp (pre ω i)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma pre_succ' (ω : ℕ → ι) (i : ℕ) : pre ω (i + 1) = ω 0 :: pre (sh 1 ω) i := by
  rw [add_comm, pre_add]
  simp [pre, sh]

lemma xinv_succ (ω : ℕ → ι) (x : ℝ) (i : ℕ) :
    S.xinv ω x (i + 1) = S.xinv (sh 1 ω) ((x - S.u (ω 0)) / S.l (ω 0)) i := by
  simp only [xinv, pre_succ', trn, slp]
  have h1 := S.l_ne (ω 0)
  have h2 := S.slp_ne (pre (sh 1 ω) i)
  field_simp
  ring

/-- Logarithmic form of the predicted probability along a sequence. -/
theorem log_Qx {q : ℤ → ι → ℝ} (hq : ∀ z i, 0 < q z i) (s b : ℝ) (ω : ℕ → ι) (x : ℝ) (k : ℕ) :
    -log (S.Qx q s b x (pre ω k)) =
      ∑ i ∈ Finset.range k, -log (q ⌊(S.xinv ω x i + b) / s⌋ (ω i)) := by
  induction k generalizing ω x with
  | zero => simp [Qx, pre]
  | succ k ih =>
    rw [pre_succ', Qx, log_mul (hq _ _).ne' (S.Qx_pos hq s b _ _).ne', neg_add, ih,
      Finset.sum_range_succ']
    have hx0 : S.xinv ω x 0 = x := by simp [xinv, pre, trn, slp]
    have hω : ∀ i, ω (i + 1) = sh 1 ω i := fun i => by simp [sh, add_comm]
    simp_rw [S.xinv_succ, hω, hx0]
    ring

lemma abs_slp_pre_mono (ω : ℕ → ι) {i k : ℕ} (hik : i ≤ k) :
    |S.slp (pre ω k)| ≤ |S.slp (pre ω i)| := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [pre_add, slp_append, abs_mul]
  have h := (S.abs_slp_le (pre (sh i ω) d)).trans (pow_le_one₀ S.rmax_nonneg S.rmax_lt_one.le)
  exact mul_le_of_le_one_right (abs_nonneg _) h

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Comparison of the prediction cost along the actual word with the window cost. -/
theorem cost_compare {m : ℕ} {s b θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (ω : ℕ → ι) (j k : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℕ}
    (hz1 : z * δ ≤ S.Tout (sh j ω)) (hz2 : S.Tout (sh j ω) < (z + 1) * δ)
    (hsmall : δ ≤ S.rmax ^ (m + 1) * |S.slp (pre (sh j ω) k)|) {i : ℕ} (hi : i < k) :
    -log (S.qvec m s b θ ⌊(S.xinv (sh j ω) (z * δ) i + b) / s⌋ ((sh j ω) i)) ≤
      S.Fpred m s b θ (win (m + 1) (j + i) ω) := by
  set ω' := sh j ω
  set r := S.rmax ^ (m + 1)
  set v := win (m + 1) (j + i) ω
  have hslpi : 0 < |S.slp (pre ω' i)| := abs_pos.mpr (S.slp_ne _)
  -- the inverted cell corner is close to the tail output
  have h1 : |S.Tout (sh i ω') - S.xinv ω' (z * δ) i| ≤ r := by
    have e := S.Tout_eq ω' i
    have : S.Tout (sh i ω') - S.xinv ω' (z * δ) i = (S.Tout ω' - z * δ) / S.slp (pre ω' i) := by
      simp only [xinv]
      have hne := S.slp_ne (pre ω' i)
      rw [e]
      field_simp
      ring
    rw [this, abs_div, div_le_iff₀ hslpi]
    have hmono := S.abs_slp_pre_mono ω' hi.le
    have hd : |S.Tout ω' - z * δ| ≤ δ := by
      rw [abs_le]; constructor <;> linarith
    calc |S.Tout ω' - z * δ| ≤ δ := hd
      _ ≤ r * |S.slp (pre ω' k)| := hsmall
      _ ≤ r * |S.slp (pre ω' i)| := mul_le_mul_of_nonneg_left hmono (pow_nonneg S.rmax_nonneg _)
  -- the tail output is close to the output of the window
  have h2 : |S.Tout (sh i ω') - S.trn (List.ofFn v)| ≤ r := by
    have e := S.Tout_eq (sh i ω') (m + 1)
    have hv : pre (sh i ω') (m + 1) = List.ofFn v := by
      rw [show sh i ω' = sh (j + i) ω from sh_sh i j ω, pre_win]
    rw [e, hv, add_sub_cancel_left, abs_mul]
    have ht := S.Tout_mem (sh (m + 1) (sh i ω'))
    calc |S.slp (List.ofFn v)| * |S.Tout (sh (m + 1) (sh i ω'))| ≤ r * 1 :=
          mul_le_mul (by simpa using S.abs_slp_le (List.ofFn v)) (by rw [abs_of_nonneg ht.1]; exact ht.2)
            (abs_nonneg _) (pow_nonneg S.rmax_nonneg _)
      _ = r := mul_one r
  have hclose : |S.xinv ω' (z * δ) i - S.trn (List.ofFn v)| ≤ 2 * r := by
    calc |S.xinv ω' (z * δ) i - S.trn (List.ofFn v)|
        ≤ |S.Tout (sh i ω') - S.xinv ω' (z * δ) i| + |S.Tout (sh i ω') - S.trn (List.ofFn v)| := by
          rw [abs_sub_comm (S.Tout (sh i ω')) (S.xinv ω' (z * δ) i)]
          exact abs_sub_le _ _ _
      _ ≤ r + r := add_le_add h1 h2
      _ = 2 * r := by ring
  have hv0 : v 0 = ω' i := by simp [v, win, ω', sh]
  have hc0 : 0 ≤ -log (S.qvec m s b θ ⌊(S.xinv ω' (z * δ) i + b) / s⌋ (ω' i)) :=
    neg_nonneg.mpr (log_nonpos (S.qvec_pos hθ hθ1 _ _).le (S.qvec_le_one hθ hθ1 _ _))
  unfold Fpred
  split_ifs with hgood
  · -- the label is determined by the window
    rw [← hv0]
    set t := S.trn (List.ofFn v)
    set x := S.xinv ω' (z * δ) i
    have hx1 : t - 2 * r ≤ x := by have := (abs_le.mp hclose).1; linarith
    have hx2 : x ≤ t + 2 * r := by have := (abs_le.mp hclose).2; linarith
    have a1 : ⌊(t - 2 * r + b) / s⌋ ≤ ⌊(x + b) / s⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le)
    have a2 : ⌊(x + b) / s⌋ ≤ ⌊(t + 2 * r + b) / s⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le)
    have a3 : ⌊(t - 2 * r + b) / s⌋ ≤ ⌊(t + b) / s⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith [pow_nonneg S.rmax_nonneg (m + 1)]) hs.le)
    have a4 : ⌊(t + b) / s⌋ ≤ ⌊(t + 2 * r + b) / s⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith [pow_nonneg S.rmax_nonneg (m + 1)]) hs.le)
    have hg' : ⌊(t - 2 * r + b) / s⌋ = ⌊(t + 2 * r + b) / s⌋ := hgood
    have hfl : ⌊(x + b) / s⌋ = ⌊(t + b) / s⌋ := by omega
    rw [hfl]
  · -- the maximal cost
    have hq := S.qvec_ge (m := m) (s := s) (b := b) hθ hθ1 ⌊(S.xinv ω' (z * δ) i + b) / s⌋ (ω' i)
    have hpos : 0 < θ / Fintype.card ι := div_pos hθ card_pos'
    have := Real.log_le_log hpos hq
    rw [log_div hθ.ne' card_pos'.ne'] at this
    rw [log_div (card_pos'.ne') hθ.ne']
    linarith

end AffSys
end
end Okamoto.Info
