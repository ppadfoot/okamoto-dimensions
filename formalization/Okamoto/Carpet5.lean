import Okamoto.Carpet4
/-!
# Theorem 2: repeating a finite selection

Classify the rows of a type dyadically by `N_j`, keep the class and the residue of `j` modulo four
carrying the largest part of `Z = Σ_j N_j^θ`, and in each kept row keep `L = ⌈2^h/4⌉` fast
indices of one residue modulo four.  With `B` kept rows, `B L^θ ≥ Z / (32 (H+1))`, where
`H + 1` is the number of dyadic classes.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet

lemma exists_residue (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ j ∈ s, 0 ≤ f j) :
    ∃ r < 4, ∑ j ∈ s, f j ≤ 4 * ∑ j ∈ s.filter (fun j => j % 4 = r), f j := by
  have hs : ∑ j ∈ s, f j = ∑ r ∈ Finset.range 4, ∑ j ∈ s.filter (fun j => j % 4 = r), f j :=
    (Finset.sum_fiberwise_of_maps_to (g := fun j => j % 4)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j (by norm_num))) f).symm
  obtain ⟨r, hr, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range 4)
    (f := fun _ => (∑ j ∈ s, f j) / 4) (g := fun r => ∑ j ∈ s.filter (fun j => j % 4 = r), f j)
    (by simp) (by rw [← hs]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; linarith)
  exact ⟨r, Finset.mem_range.mp hr, by linarith⟩

lemma exists_residue_card (C : Finset ℕ) : ∃ r < 4, C.card ≤ 4 * (C.filter fun i => i % 4 = r).card := by
  have := exists_residue C (fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
  obtain ⟨r, hr, h⟩ := this
  refine ⟨r, hr, ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- **The selection.** -/
theorem select (rows : Finset ℕ) (cols : ℕ → Finset ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (Hm : ℕ) (hHm : ∀ j ∈ rows, (cols j).card < 2 ^ (Hm + 1))
    (hne : ∀ j ∈ rows, (cols j).Nonempty) :
    ∃ (L : ℕ) (Rsel : Finset ℕ) (Csel : ℕ → Finset ℕ), 1 ≤ L ∧ Rsel ⊆ rows ∧
      (∀ j ∈ Rsel, Csel j ⊆ cols j ∧ (Csel j).card = L) ∧
      (∀ j ∈ Rsel, ∀ j' ∈ Rsel, j % 4 = j' % 4) ∧
      (∀ j ∈ Rsel, ∀ i ∈ Csel j, ∀ i' ∈ Csel j, i % 4 = i' % 4) ∧
      ∑ j ∈ rows, ((cols j).card : ℝ) ^ θ ≤ 32 * (Hm + 1) * (Rsel.card * (L : ℝ) ^ θ) := by
  classical
  set N : ℕ → ℕ := fun j => (cols j).card
  set f : ℕ → ℝ := fun j => (N j : ℝ) ^ θ
  have hf : ∀ j, 0 ≤ f j := fun j => by positivity
  set cls : ℕ → ℕ := fun j => Nat.log 2 (N j)
  have hcls : ∀ j ∈ rows, cls j ∈ Finset.range (Hm + 1) := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt_succ
      (Nat.log_lt_of_lt_pow (Finset.card_pos.mpr (hne j hj)).ne' (hHm j hj))))
  have hsplit : ∑ j ∈ rows, f j = ∑ h ∈ Finset.range (Hm+1), ∑ j ∈ rows.filter (fun j => cls j = h), f j :=
    (Finset.sum_fiberwise_of_maps_to hcls f).symm
  obtain ⟨h, -, hh⟩ := Finset.exists_le_of_sum_le (s := Finset.range (Hm+1))
    (f := fun _ => (∑ j ∈ rows, f j) / (Hm + 1))
    (g := fun h => ∑ j ∈ rows.filter (fun j => cls j = h), f j)
    (by simp) (by
      rw [← hsplit]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
      rw [mul_div_cancel₀ _ (by positivity)])
  obtain ⟨r, -, hr⟩ := exists_residue (rows.filter fun j => cls j = h) f (fun j _ => hf j)
  set Rsel := (rows.filter fun j => cls j = h).filter fun j => j % 4 = r
  set L : ℕ := (2 ^ h + 3) / 4
  have hL1 : 1 ≤ L := by
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; omega
  have hL4 : 2 ^ h ≤ 4 * L := by omega
  -- each kept row has `2^h ≤ N_j < 2^{h+1}`
  have hNj : ∀ j ∈ Rsel, 2 ^ h ≤ N j ∧ N j < 2 ^ (h + 1) := by
    intro j hj
    simp only [Rsel, Finset.mem_filter] at hj
    obtain ⟨⟨hj, hc⟩, -⟩ := hj
    have hpos : N j ≠ 0 := (Finset.card_pos.mpr (hne j hj)).ne'
    rw [← hc]
    exact ⟨Nat.pow_log_le_self 2 hpos, Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hcol : ∀ j ∈ Rsel, ∃ C ⊆ cols j, C.card = L ∧ ∀ i ∈ C, ∀ i' ∈ C, i % 4 = i' % 4 := by
    intro j hj
    obtain ⟨r', -, hr'⟩ := exists_residue_card (cols j)
    have hge : L ≤ ((cols j).filter fun i => i % 4 = r').card := by
      have := (hNj j hj).1; simp only [N] at this; omega
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨C, hCsub.trans (Finset.filter_subset _ _), hCcard, fun i hi i' hi' => ?_⟩
    have h1 := (Finset.mem_filter.mp (hCsub hi)).2
    have h2 := (Finset.mem_filter.mp (hCsub hi')).2
    rw [h1, h2]
  choose! Csel hCsub hCcard hCres using hcol
  refine ⟨L, Rsel, Csel, hL1, fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,
    fun j hj => ⟨hCsub j hj, hCcard j hj⟩, fun j hj j' hj' => ?_, hCres, ?_⟩
  · rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj').2]
  · -- the counting
    have hbound : ∀ j ∈ Rsel, f j ≤ 8 * (L : ℝ) ^ θ := by
      intro j hj
      have h8 : (N j : ℝ) ≤ 8 * L := by
        have := (hNj j hj).2; rw [pow_succ] at this
        have : N j ≤ 8 * L := by omega
        exact_mod_cast this
      calc f j = (N j : ℝ) ^ θ := rfl
        _ ≤ (8 * L : ℝ) ^ θ := rpow_le_rpow (Nat.cast_nonneg _) h8 hθ0.le
        _ = (8:ℝ) ^ θ * (L : ℝ) ^ θ := mul_rpow (by norm_num) (Nat.cast_nonneg _)
        _ ≤ 8 * (L : ℝ) ^ θ := by
            gcongr
            calc (8:ℝ) ^ θ ≤ 8 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hθ1
              _ = 8 := rpow_one 8
    have hsum : ∑ j ∈ Rsel, f j ≤ Rsel.card * (8 * (L : ℝ) ^ θ) := by
      calc ∑ j ∈ Rsel, f j ≤ ∑ _j ∈ Rsel, 8 * (L : ℝ) ^ θ := Finset.sum_le_sum hbound
        _ = Rsel.card * (8 * (L : ℝ) ^ θ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hHpos : (0:ℝ) < Hm + 1 := by positivity
    have hh' : ∑ j ∈ rows, f j ≤ (Hm + 1) * ∑ j ∈ rows.filter (fun j => cls j = h), f j := by
      rw [div_le_iff₀ hHpos] at hh; linarith
    calc ∑ j ∈ rows, ((cols j).card : ℝ) ^ θ = ∑ j ∈ rows, f j := rfl
      _ ≤ (Hm + 1) * (4 * ∑ j ∈ Rsel, f j) := by
          refine hh'.trans (mul_le_mul_of_nonneg_left hr hHpos.le)
      _ ≤ (Hm + 1) * (4 * (Rsel.card * (8 * (L : ℝ) ^ θ))) := by gcongr
      _ = 32 * (Hm + 1) * (Rsel.card * (L : ℝ) ^ θ) := by ring

end Carpet
end
end Okamoto
