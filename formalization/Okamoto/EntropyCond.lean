import Okamoto.Iid

/-! # Mutual information, conditional counts and dependent products -/

namespace Okamoto.Info
open Real Finset

variable {Ω Ω' α β γ : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

/-- Mutual information. -/
noncomputable def minfo (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ent P X + ent P Y - ent P (pr X Y)

variable {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β}

lemma ent_pr_comm (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ent P (pr X Y) = ent P (pr Y X) :=
  ent_congr fun ω ω' => by simp only [pr, Prod.mk.injEq]; tauto

lemma minfo_comm (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : minfo P X Y = minfo P Y X := by
  unfold minfo; rw [ent_pr_comm]; ring

lemma minfo_nonneg (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) : 0 ≤ minfo P X Y := by
  unfold minfo; linarith [ent_pr_le (X := X) (Y := Y) hP h1]

lemma minfo_le_left (hP : ∀ ω, 0 ≤ P ω) : minfo P X Y ≤ ent P X := by
  unfold minfo; linarith [ent_le_pr' (X := X) (Y := Y) hP]

lemma minfo_le_right (hP : ∀ ω, 0 ≤ P ω) : minfo P X Y ≤ ent P Y := by
  unfold minfo; linarith [ent_le_pr (X := X) (Y := Y) hP]

/-- Data processing: a function of `Y` carries less information about `X`. -/
lemma minfo_comp_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (f : β → γ) :
    minfo P X (f ∘ Y) ≤ minfo P X Y := by
  have hs := ent_submod (X := X) (Y := f ∘ Y) (Z := Y) hP h1
  have e1 : ent P (pr X (pr (f ∘ Y) Y)) = ent P (pr X Y) :=
    ent_congr fun ω ω' => by
      simp only [pr, Prod.mk.injEq, Function.comp]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [h3], h3⟩
  have e2 : ent P (pr (f ∘ Y) Y) = ent P Y :=
    ent_congr fun ω ω' => by
      simp only [pr, Prod.mk.injEq, Function.comp]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨by rw [h], h⟩
  rw [e1, e2] at hs
  unfold minfo; linarith

/-- A conditional count, varying with the conditioning value, bounds the
conditional entropy. -/
theorem ent_pr_le_add_sum_log (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (K : β → ℕ)
    (hK : ∀ b, 0 < K b) (S : β → Finset α) (hS : ∀ b, (S b).card ≤ K b)
    (hXY : ∀ ω, 0 < P ω → X ω ∈ S (Y ω)) :
    ent P (pr X Y) ≤ ent P Y + ∑ ω, P ω * log (K (Y ω)) := by
  have hK' : ∀ b, (0:ℝ) < K b := fun b => by exact_mod_cast hK b
  have hc := ent_le_cross (X := pr X Y) hP h1 (fun q => mass P Y q.2 / K q.2)
    (fun ω h => div_pos (mass_pos hP h) (hK' _)) (by
      set B := (univ.image Y).biUnion (fun y => (S y).image (fun x => (x, y)))
      calc ∑ q ∈ (univ.filter fun ω => 0 < P ω).image (pr X Y), mass P Y q.2 / K q.2
          ≤ ∑ q ∈ B, mass P Y q.2 / K q.2 := by
            refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ =>
              div_nonneg (mass_nonneg hP _) (hK' _).le
            obtain ⟨ω, hω, rfl⟩ := mem_image.mp hq
            exact mem_biUnion.mpr ⟨Y ω, mem_image_of_mem Y (mem_univ _),
              mem_image.mpr ⟨X ω, hXY ω (mem_filter.mp hω).2, rfl⟩⟩
        _ = ∑ y ∈ univ.image Y, ∑ q ∈ (S y).image (fun x => (x, y)), mass P Y q.2 / K q.2 := by
            refine sum_biUnion fun y _ y' _ hne => Finset.disjoint_left.mpr fun q hq hq' => ?_
            obtain ⟨x, _, rfl⟩ := mem_image.mp hq
            obtain ⟨x', _, he⟩ := mem_image.mp hq'
            exact hne (Prod.mk.inj he).2.symm
        _ ≤ ∑ y ∈ univ.image Y, mass P Y y := by
            refine sum_le_sum fun y _ => ?_
            rw [sum_image (fun x _ x' _ h => (Prod.mk.inj h).1)]
            simp only [sum_const, nsmul_eq_mul]
            rw [mul_div_assoc', div_le_iff₀ (hK' y), mul_comm]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS y) (mass_nonneg hP y)
        _ = 1 := by rw [sum_mass, h1])
  refine hc.trans_eq ?_
  rw [ent_eq P Y, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hP ω).lt_or_eq with h | h
  · simp only [pr]; rw [log_div (mass_pos hP h).ne' (hK' _).ne']; ring
  · rw [← h]; simp

/-- Entropy of a letter followed by a variable depending on it, under product
weights. -/
theorem ent_prodW_dep [Fintype α] {p : α → ℝ} {P' : Ω' → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hP' : ∀ ω, 0 ≤ P' ω) (hP'1 : ∑ ω, P' ω = 1) (Yd : α → Ω' → β) :
    ent (prodW p P') (fun ω => (ω.1, Yd ω.1 ω.2)) = ent p id + ∑ i, p i * ent P' (Yd i) := by
  have hm : ∀ i y, mass (prodW p P') (fun ω => (ω.1, Yd ω.1 ω.2)) (i, y) =
      p i * mass P' (Yd i) y := by
    intro i y
    simp only [mass, sum_filter, Fintype.sum_prod_type, prodW, Prod.mk.injEq]
    rw [mul_sum, sum_eq_single i]
    · refine sum_congr rfl fun ω' _ => ?_
      by_cases h : Yd i ω' = y <;> simp [h]
    · intro j _ hj; simp [hj]
    · simp
  have hmi : ∀ i, mass p id i = p i := fun i => by
    rw [mass]; have : univ.filter (fun j : α => id j = i) = {i} := by ext; simp
    rw [this, sum_singleton]
  rw [ent_eq, ent_eq, Fintype.sum_prod_type]
  simp only [hm, hmi, id, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [prodW]
  rcases (hp i).lt_or_eq with hpi | hpi
  · have : ∑ ω', p i * P' ω' * -log (p i) = p i * -log (p i) := by
      rw [← sum_mul, ← mul_sum, hP'1, mul_one]
    rw [← this, ent_eq P' (Yd i), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ω' _ => ?_
    rcases (hP' ω').lt_or_eq with hw | hw
    · rw [log_mul hpi.ne' (mass_pos hP' hw).ne']; ring
    · rw [← hw]; simp
  · rw [← hpi]; simp

/-- Information carried by the first letter under product weights. -/
theorem minfo_prodW_first [Fintype α] {p : α → ℝ} {P' : Ω' → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hP' : ∀ ω, 0 ≤ P' ω) (hP'1 : ∑ ω, P' ω = 1) (Yd : α → Ω' → β) :
    minfo (prodW p P') (fun ω => ω.1) (fun ω => Yd ω.1 ω.2) =
      ent (prodW p P') (fun ω => Yd ω.1 ω.2) - ∑ i, p i * ent P' (Yd i) := by
  unfold minfo
  have hf := ent_prodW_fst (P₁ := p) hP'1 (id : α → α)
  simp only [id] at hf
  rw [show pr (fun ω : α × Ω' => ω.1) (fun ω => Yd ω.1 ω.2) = fun ω => (ω.1, Yd ω.1 ω.2) from rfl,
    ent_prodW_dep hp hP' hP'1, hf]
  ring

end Okamoto.Info
