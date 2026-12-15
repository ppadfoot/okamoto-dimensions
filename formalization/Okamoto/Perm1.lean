import Okamoto.BoxR6
/-!
# Theorem 21, codes

Ternary codes `ω : ℕ → {0,1,2}`, their times `tv ω = Σ ω_j 3^{-(j+1)}`, prefixes and shifts,
and level-wise digit permutations `pact pm ω = (pm_j (ω_j))_j`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- Ternary codes. -/
abbrev Code := ℕ → Digit

/-- The time of a code. -/
def tv (ω : Code) : ℝ := ∑' j, ((ω j).val : ℝ) / 3 ^ (j+1)

/-- The first `n` letters. -/
def cpre (ω : Code) (n : ℕ) : Block := List.ofFn fun j : Fin n => ω j

/-- The code after the first `n` letters. -/
def cshift (ω : Code) (n : ℕ) : Code := fun j => ω (j + n)

/-- Level-wise digit permutations. -/
def pact (pm : ℕ → Equiv.Perm Digit) (ω : Code) : Code := fun j => pm j (ω j)

/-- The inverse permutations. -/
def pinv (pm : ℕ → Equiv.Perm Digit) : ℕ → Equiv.Perm Digit := fun j => (pm j)⁻¹

lemma pact_pinv (pm : ℕ → Equiv.Perm Digit) (ω : Code) : pact pm (pact (pinv pm) ω) = ω := by
  funext j; simp [pact, pinv]

lemma pinv_pact (pm : ℕ → Equiv.Perm Digit) (ω : Code) : pact (pinv pm) (pact pm ω) = ω := by
  funext j; simp [pact, pinv]

lemma digit_le_two (d : Digit) : ((d.val : ℕ) : ℝ) ≤ 2 := by
  exact_mod_cast (show d.val ≤ 2 by omega)

lemma tv_term_le (ω : Code) (j : ℕ) : ((ω j).val : ℝ) / 3 ^ (j+1) ≤ 2 / 3 * (1/3) ^ j := by
  rw [div_le_iff₀ (by positivity), pow_succ]
  have := digit_le_two (ω j)
  have h : (2:ℝ) / 3 * (1/3) ^ j * (3 ^ j * 3) = 2 := by
    rw [one_div_pow]; field_simp
  linarith

lemma summable_tv (ω : Code) : Summable fun j => ((ω j).val : ℝ) / 3 ^ (j+1) :=
  Summable.of_nonneg_of_le (fun j => by positivity) (tv_term_le ω)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

lemma tv_nonneg (ω : Code) : 0 ≤ tv ω := tsum_nonneg fun j => by positivity

lemma tv_le_one (ω : Code) : tv ω ≤ 1 := by
  calc tv ω ≤ ∑' j : ℕ, 2 / 3 * (1/3:ℝ) ^ j :=
        (summable_tv ω).tsum_le_tsum (tv_term_le ω)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    _ = 1 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma tv_mem (ω : Code) : tv ω ∈ I := ⟨tv_nonneg ω, tv_le_one ω⟩

lemma tv_step (ω : Code) : tv ω = hor (ω 0) (tv (cshift ω 1)) := by
  unfold tv hor cshift
  rw [(summable_tv ω).tsum_eq_zero_add]
  have : ∑' j : ℕ, ((ω (j+1)).val : ℝ) / 3 ^ (j + 1 + 1) =
      (1/3) * ∑' j : ℕ, ((ω (j+1)).val : ℝ) / 3 ^ (j+1) := by
    rw [← tsum_mul_left]; congr 1; funext j; rw [pow_succ]; field_simp
  rw [this]; simp only [zero_add, pow_one]; ring

lemma cshift_cshift (ω : Code) (m n : ℕ) : cshift (cshift ω m) n = cshift ω (n + m) := by
  funext j; simp only [cshift]; ring_nf

lemma cpre_succ (ω : Code) (n : ℕ) : cpre ω (n+1) = cpre ω n ++ [ω n] := by
  simp only [cpre, List.ofFn_succ', List.concat_eq_append]; rfl

/-- **Prefix decomposition.** -/
lemma tv_pre (ω : Code) (n : ℕ) : tv ω = H (cpre ω n) (tv (cshift ω n)) := by
  induction n with
  | zero =>
    have : cshift ω 0 = ω := by funext j; simp [cshift]
    simp [cpre, H, this]
  | succ n ih =>
    rw [ih, cpre_succ, H_append]
    congr 1
    rw [tv_step (cshift ω n), cshift_cshift]
    simp [H, cshift, add_comm]

lemma cpre_length (ω : Code) (n : ℕ) : (cpre ω n).length = n := List.length_ofFn

lemma cpre_mem_words (ω : Code) (n : ℕ) : cpre ω n ∈ words n := mem_words.mpr (cpre_length ω n)

/-- The time lies in the column of the prefix. -/
lemma tv_col (ω : Code) (n : ℕ) :
    tv ω ∈ Icc (idx (cpre ω n) * mesh n) (idx (cpre ω n) * mesh n + mesh n) := by
  rw [tv_pre ω n]; exact col_H (cpre_mem_words ω n) (tv_mem _)

lemma tv_mem_H (ω : Code) (n : ℕ) : tv ω ∈ H (cpre ω n) '' I :=
  ⟨_, tv_mem _, (tv_pre ω n).symm⟩

lemma continuous_tv : Continuous tv := by
  refine continuous_tsum (fun j => ?_) ((summable_geometric_of_lt_one (r := (1/3:ℝ))
    (by norm_num) (by norm_num)).mul_left (2/3)) fun j ω => ?_
  · exact (continuous_of_discreteTopology (f := fun d : Digit => ((d.val : ℝ)) / 3 ^ (j+1))).comp
      (continuous_apply j)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact tv_term_le ω j

/-- Concatenation of a word and a code. -/
def ccat (w : Block) (ω : Code) : Code := fun j =>
  if h : j < w.length then w.get ⟨j, h⟩ else ω (j - w.length)

lemma cpre_ccat (w : Block) (ω : Code) : cpre (ccat w ω) w.length = w := by
  refine List.ext_get (by simp [cpre]) fun j h1 h2 => ?_
  simp [cpre, ccat, h2]

lemma cshift_ccat (w : Block) (ω : Code) : cshift (ccat w ω) w.length = ω := by
  funext j; simp [cshift, ccat]

lemma tv_ccat (w : Block) (ω : Code) : tv (ccat w ω) = H w (tv ω) := by
  have := tv_pre (ccat w ω) w.length
  rwa [cpre_ccat, cshift_ccat] at this

/-- Every point of `[0,1]` is the time of a code. -/
theorem range_tv : range tv = I := by
  refine Subset.antisymm (range_subset_iff.mpr tv_mem) ?_
  have hcl : IsClosed (range tv) := (isCompact_range continuous_tv).isClosed
  intro x hx
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (mesh_tendsto.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w, hw, t, ht, rfl⟩ := H_surj n hx
  refine ⟨tv (ccat w fun _ => 0), ⟨_, rfl⟩, ?_⟩
  have h0 : tv (fun _ => (0:Digit)) = 0 := by simp [tv]
  rw [tv_ccat, h0, H_eq, H_eq, Real.dist_eq, mem_words.mp hw]
  rw [show (↑(idx w) + t) * mesh n - (↑(idx w) + 0) * mesh n = t * mesh n by ring,
    abs_of_nonneg (mul_nonneg ht.1 (mesh_pos n).le)]
  calc t * mesh n ≤ 1 * mesh n := mul_le_mul_of_nonneg_right ht.2 (mesh_pos n).le
    _ < ε := by linarith

lemma exists_code (x : ℝ) (hx : x ∈ I) : ∃ ω : Code, tv ω = x := by
  rw [← range_tv] at hx; exact hx

/-- Every point of a ternary column is the time of a code with that prefix. -/
lemma exists_code_pre {w : Block} {x : ℝ} (hx : x ∈ H w '' I) :
    ∃ ω : Code, cpre ω w.length = w ∧ tv ω = x := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨ω0, rfl⟩ := exists_code t ht
  exact ⟨ccat w ω0, cpre_ccat w ω0, tv_ccat w ω0⟩

lemma cpre_eq_iff {ω ω' : Code} {n : ℕ} : cpre ω n = cpre ω' n ↔ ∀ j < n, ω j = ω' j := by
  constructor
  · intro h j hj
    have := congrArg (fun L : Block => L[j]?) h
    simpa [cpre, hj] using this
  · intro h
    simp only [cpre]
    congr 1; funext j; exact h j j.2

lemma cpre_pact_eq {pm : ℕ → Equiv.Perm Digit} {ω ω' : Code} {n : ℕ} (h : cpre ω n = cpre ω' n) :
    cpre (pact pm ω) n = cpre (pact pm ω') n := by
  rw [cpre_eq_iff] at h ⊢
  intro j hj; simp [pact, h j hj]

/-- Codes with prefix `w` of length `n`. -/
lemma cpre_eq_of_idx {ω ω' : Code} {n : ℕ} (h : idx (cpre ω n) = idx (cpre ω' n)) :
    cpre ω n = cpre ω' n :=
  idx_inj (by rw [cpre_length, cpre_length]) h

end
end Okamoto
