import Okamoto.UpperTools

/-! # The Gibbs law on a type (Section 4, upper bound of Lemma 5)

On the words of length `l` with `k` middle digits, the law with row weights
proportional to `M_j^{Y/X}` and uniform weights within rows attains the Gibbs
identity `log Σ_j M_j^{Y/X} / Y = H(W)/X + (1/Y - 1/X) H(J)`. Words are
parametrized by `m` blocks of length `N` and a remainder. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

variable {a : ℝ} {N m r k : ℕ}

/-- The Gibbs law on the words of length `mN + r` with `k` middle digits. -/
def gibbsQ (a : ℝ) (N m r k : ℕ) (q : (Fin m → Fin N → Digit) × (Fin r → Digit)) : ℝ :=
  if wordBR q ∈ W (m * N + r) k then
    (M a (m * N + r) k (row a (m * N + r) k (wordBR q)) : ℝ) ^ (theta a (m * N + r) k - 1) /
      pressure a (m * N + r) k
  else 0

lemma sum_W_row (l k : ℕ) (f : ℕ → ℝ) :
    ∑ w ∈ W l k, f (row a l k w) = ∑ j ∈ rows a l k, (M a l k j : ℝ) * f j := by
  rw [← sum_fiberwise_of_maps_to (s := W l k) (t := rows a l k) (g := row a l k)
    (fun w hw => mem_image_of_mem _ hw)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2], sum_const, nsmul_eq_mul]
  rfl

lemma M_mul_rpow {l k j : ℕ} (hj : j ∈ rows a l k) (θ : ℝ) :
    (M a l k j : ℝ) * (M a l k j : ℝ) ^ (θ - 1) = (M a l k j : ℝ) ^ θ := by
  have hM : (0:ℝ) < M a l k j := by exact_mod_cast M_pos hj
  rw [rpow_sub_one hM.ne']; field_simp

lemma pressure_pos_W {l k : ℕ} (hne : (W l k).Nonempty) : 0 < pressure a l k := by
  obtain ⟨w, hw⟩ := hne
  unfold pressure
  refine sum_pos (fun j hj => ?_) ⟨row a l k w, mem_image_of_mem _ hw⟩
  have := M_pos hj; positivity

lemma gibbsQ_nonneg (hne : (W (m * N + r) k).Nonempty) (q) : 0 ≤ gibbsQ a N m r k q := by
  unfold gibbsQ
  have := pressure_pos_W (a := a) hne
  split_ifs <;> positivity

lemma sum_gibbs (f : ℕ → ℝ) :
    ∑ q, gibbsQ a N m r k q * f (row a (m * N + r) k (wordBR q)) =
      ∑ j ∈ rows a (m * N + r) k, (M a (m * N + r) k j : ℝ) ^ theta a (m * N + r) k /
        pressure a (m * N + r) k * f j := by
  set l := m * N + r
  set F : Block → ℝ := fun w => (if w ∈ W l k then (M a l k (row a l k w) : ℝ) ^
    (theta a l k - 1) / pressure a l k else 0) * f (row a l k w)
  have e0 : ∑ q, gibbsQ a N m r k q * f (row a l k (wordBR q)) = ∑ q, F (wordBR q) := rfl
  rw [e0, sum_wordBR F]
  simp only [F, ite_mul, zero_mul]
  rw [← sum_filter, show (words l).filter (fun w => w ∈ W l k) = W l k by
    ext w; simp only [mem_filter, mem_words, mem_W]; tauto]
  rw [sum_W_row l k (fun j => (M a l k j : ℝ) ^ (theta a l k - 1) / pressure a l k * f j)]
  refine sum_congr rfl fun j hj => ?_
  rw [← M_mul_rpow hj (theta a l k)]; ring

lemma gibbsQ_sum (hne : (W (m * N + r) k).Nonempty) : ∑ q, gibbsQ a N m r k q = 1 := by
  have := sum_gibbs (a := a) (N := N) (m := m) (r := r) (k := k) (fun _ => 1)
  simp only [mul_one] at this
  rw [this, ← sum_div]
  exact div_self (pressure_pos_W hne).ne'

lemma mass_id_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Ω → ℝ) (x : Ω) :
    mass P id x = P x := by
  rw [mass]
  have : univ.filter (fun ω : Ω => id ω = x) = {x} := by ext; simp
  rw [this, sum_singleton]

lemma gibbsQ_pos_mem {q} (h : gibbsQ a N m r k q ≠ 0) : wordBR q ∈ W (m * N + r) k := by
  unfold gibbsQ at h; split_ifs at h with hw
  · exact hw
  · exact absurd rfl h

lemma mass_gibbs_row {j : ℕ} (hj : j ∈ rows a (m * N + r) k) :
    mass (gibbsQ a N m r k) (fun q => row a (m * N + r) k (wordBR q)) j =
      (M a (m * N + r) k j : ℝ) ^ theta a (m * N + r) k / pressure a (m * N + r) k := by
  rw [mass_eq_sum_ind]
  have := sum_gibbs (a := a) (N := N) (m := m) (r := r) (k := k) (fun i => if i = j then 1 else 0)
  rw [this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' _ j, if_pos hj]

/-- **The Gibbs identity.** -/
theorem gibbs_identity (ha12 : 1/2 < a) (ha1 : a < 1) (hl : 0 < m * N + r)
    (hne : (W (m * N + r) k).Nonempty) :
    ent (gibbsQ a N m r k) wordBR / X (m * N + r) +
        (1 / Y a (m * N + r) k - 1 / X (m * N + r)) *
          ent (gibbsQ a N m r k) (fun q => row a (m * N + r) k (wordBR q)) =
      log (pressure a (m * N + r) k) / Y a (m * N + r) k := by
  classical
  set l := m * N + r
  set Q := gibbsQ a N m r k
  set J := fun q => row a l k (wordBR q)
  set Z := pressure a l k
  set θ := theta a l k
  have hZ : 0 < Z := pressure_pos_W hne
  have hQ1 : ∑ q, Q q = 1 := gibbsQ_sum hne
  obtain ⟨w₀, hw₀⟩ := hne
  have hk : k ≤ l := by have := mem_W.mp hw₀; rw [← this.2, ← this.1]; exact mid_le _
  have hYp : 0 < Y a l k := Y_pos ha12 ha1 hl hk
  have hX : 0 < X l := X_pos hl
  have hθ : θ = Y a l k / X l := rfl
  -- surprisal forms
  have hrow : ∀ q, Q q ≠ 0 → J q ∈ rows a l k := fun q h => mem_image_of_mem _ (gibbsQ_pos_mem h)
  have hMp : ∀ q, Q q ≠ 0 → (0:ℝ) < M a l k (J q) := fun q h => by exact_mod_cast M_pos (hrow q h)
  have hQval : ∀ q, Q q ≠ 0 → Q q = (M a l k (J q) : ℝ) ^ (θ - 1) / Z := fun q h => by
    simp only [Q, gibbsQ, if_pos (gibbsQ_pos_mem h)]; rfl
  set E := ∑ q, Q q * log (M a l k (J q))
  have hW : ent Q wordBR = log Z + (1 - θ) * E := by
    have e1 : ent Q wordBR = ent Q id := ent_comp_injective (X := id) (f := wordBR) wordBR_injective
    rw [e1, ent_eq]
    have : ∀ q, Q q * -log (mass Q id (id q)) = Q q * (log Z + (1 - θ) * log (M a l k (J q))) := by
      intro q
      by_cases h : Q q = 0
      · rw [h]; simp
      · rw [mass_id_eq, id, hQval q h, log_div (by have := hMp q h; positivity) hZ.ne', log_rpow (hMp q h)]
        ring
    simp_rw [this]
    rw [show ∑ q, Q q * (log Z + (1 - θ) * log (M a l k (J q))) =
      (∑ q, Q q) * log Z + (1 - θ) * E by
      rw [sum_mul, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun q _ => by ring, hQ1, one_mul]
  have hJ : ent Q J = log Z - θ * E := by
    rw [ent_eq]
    have : ∀ q, Q q * -log (mass Q J (J q)) = Q q * (log Z - θ * log (M a l k (J q))) := by
      intro q
      by_cases h : Q q = 0
      · rw [h]; simp
      · rw [mass_gibbs_row (hrow q h), log_div (by have := hMp q h; positivity) hZ.ne',
          log_rpow (hMp q h)]
        ring
    simp_rw [this]
    rw [show ∑ q, Q q * (log Z - θ * log (M a l k (J q))) = (∑ q, Q q) * log Z - θ * E by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring, hQ1, one_mul]
  rw [hW, hJ, hθ]
  field_simp
  ring

end
end Okamoto
