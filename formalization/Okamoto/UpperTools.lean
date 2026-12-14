import Okamoto.CritIf

/-! # Tools for the upper bound of Lemma 5

Subadditivity of entropy over finitely many coordinates, concavity of the entropy
of a pushforward under averaging of laws, and the parametrization of words of
length `mN + r` by `m` blocks and a remainder. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

section entropy
variable {Ω α β γ : Type*} [Fintype Ω]

/-- Subadditivity over `m` coordinates. -/
theorem ent_pi_le [DecidableEq α] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) :
    ∀ {m : ℕ} (X : Fin m → Ω → α), ent P (fun ω i => X i ω) ≤ ∑ i, ent P (X i)
  | 0, X => by
    rw [ent_eq_zero_of_const h1 (fun x y => funext fun i => Fin.elim0 i)]; simp
  | m + 1, X => by
    have e : ent P (fun ω i => X i ω) =
        ent P (pr (X 0) (fun ω (i : Fin m) => X i.succ ω)) := ent_congr fun ω ω' => by
      simp only [pr, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩
      · rintro ⟨h0, hs⟩; funext i
        refine Fin.cases h0 (fun j => congrFun hs j) i
    rw [e, Fin.sum_univ_succ]
    exact (ent_pr_le hP h1).trans (add_le_add le_rfl (ent_pi_le hP h1 _))

lemma mass_comp_sum [Fintype γ] [DecidableEq β] [DecidableEq γ] (Q : Ω → ℝ) (Z : Ω → γ)
    (g : γ → β) (y : β) : mass Q (g ∘ Z) y = ∑ u, (if g u = y then mass Q Z u else 0) := by
  rw [mass_eq_sum_ind]
  have h : ∀ u, (if g u = y then mass Q Z u else 0) =
      ∑ ω, Q ω * (if Z ω = u ∧ g u = y then 1 else 0) := by
    intro u; rw [mass_eq_sum_ind]
    split_ifs with hg
    · exact sum_congr rfl fun ω _ => by simp [hg]
    · exact (sum_eq_zero fun ω _ => by simp [hg]).symm
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum, sum_eq_single (Z ω)]
  · simp [Function.comp]
  · intro u _ hu; simp [Ne.symm hu]
  · simp

/-- Concavity: the entropies of the pushforwards of `m` laws are at most `m` times
the entropy of the pushforward of their average. -/
theorem ent_avg_le [Fintype γ] [DecidableEq β] [DecidableEq γ] {Q : Ω → ℝ}
    (hQ : ∀ ω, 0 ≤ Q ω) {m : ℕ} (hm : 1 ≤ m) (Z : Fin m → Ω → γ) (g : γ → β) :
    ∑ i, ent Q (g ∘ Z i) ≤ m * ent (fun u => (1 / m : ℝ) * ∑ i, mass Q (Z i) u) g := by
  classical
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set T := univ.image g
  have hsub : ∀ i, univ.image (g ∘ Z i) ⊆ T := fun i y hy => by
    obtain ⟨ω, -, rfl⟩ := mem_image.mp hy; exact mem_image_of_mem g (mem_univ _)
  have hent : ∀ i, ent Q (g ∘ Z i) = ∑ y ∈ T, negMulLog (mass Q (g ∘ Z i) y) := fun i =>
    ent_eq_sum_of_subset T (hsub i)
  rw [ent_eq_sum_of_subset T (by intro y hy; exact hy)]
  simp_rw [hent]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hmass : mass (fun u => (1 / m : ℝ) * ∑ i, mass Q (Z i) u) g y =
      ∑ i : Fin m, (1 / m : ℝ) * mass Q (g ∘ Z i) y := by
    rw [mass_eq_sum_ind]
    simp_rw [mass_comp_sum Q _ g y]
    rw [← mul_sum, sum_comm]
    simp_rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> simp [mul_sum]
  rw [hmass]
  have hc := concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ : Fin m => (1 / m : ℝ))
    (p := fun i => mass Q (g ∘ Z i) y) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun i _ => Set.mem_Ici.mpr (mass_nonneg hQ _))
  simp only [smul_eq_mul] at hc
  rw [← mul_sum] at hc
  calc ∑ i, negMulLog (mass Q (g ∘ Z i) y) = m * ((1 / m) * ∑ i, negMulLog (mass Q (g ∘ Z i) y)) := by
        field_simp
    _ ≤ m * negMulLog (∑ i, 1 / m * mass Q (g ∘ Z i) y) := by gcongr

end entropy

section words

/-- The word made of `m` blocks of length `N` and a remainder. -/
def wordBR {N m r : ℕ} (q : (Fin m → Fin N → Digit) × (Fin r → Digit)) : Block :=
  (List.ofFn fun i => List.ofFn (q.1 i)).flatten ++ List.ofFn q.2

lemma length_flatten_blocks {N m : ℕ} (bs : Fin m → Fin N → Digit) :
    (List.ofFn fun i => List.ofFn (bs i)).flatten.length = m * N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
      ih (fun i => bs i.succ)]; ring

lemma length_wordBR {N m r : ℕ} (q : (Fin m → Fin N → Digit) × (Fin r → Digit)) :
    (wordBR q).length = m * N + r := by
  rw [wordBR, List.length_append, length_flatten_blocks, List.length_ofFn]

lemma flatten_blocks_injective {N m : ℕ} :
    Function.Injective fun bs : Fin m → Fin N → Digit => (List.ofFn fun i => List.ofFn (bs i)).flatten := by
  intro bs bs' h
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatten_cons] at h
    obtain ⟨h0, h1⟩ := List.append_inj h (by simp)
    have e0 := List.ofFn_injective h0
    have e1 := ih (bs := fun i => bs i.succ) (bs' := fun i => bs' i.succ) h1
    funext i
    refine Fin.cases e0 (fun j => congrFun e1 j) i

lemma wordBR_injective {N m r : ℕ} :
    Function.Injective (wordBR (N := N) (m := m) (r := r)) := by
  intro q q' h
  obtain ⟨h0, h1⟩ := List.append_inj h (by rw [length_flatten_blocks, length_flatten_blocks])
  exact Prod.ext (flatten_blocks_injective h0) (List.ofFn_injective h1)

lemma image_wordBR (N m r : ℕ) :
    univ.image (wordBR (N := N) (m := m) (r := r)) = words (m * N + r) := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨q, -, rfl⟩ := mem_image.mp hw
    rw [mem_words, length_wordBR]
  · rw [card_image_of_injective _ wordBR_injective, card_univ, card_words]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, mul_comm N m]

lemma sum_wordBR {N m r : ℕ} (f : Block → ℝ) :
    ∑ q : (Fin m → Fin N → Digit) × (Fin r → Digit), f (wordBR q) = ∑ w ∈ words (m * N + r), f w := by
  rw [← image_wordBR, sum_image fun q _ q' _ h => wordBR_injective h]

end words

end
end Okamoto
