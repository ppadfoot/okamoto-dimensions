import Okamoto.Entropy
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Product weights and independent letters

Entropy is additive for independent coordinates, words of independent
letters split into independent blocks, and a conditional count bounds a
conditional entropy. -/

namespace Okamoto.Info
open Real Finset

variable {Ω₁ Ω₂ α β γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

/-- Product weights. -/
def prodW (P₁ : Ω₁ → ℝ) (P₂ : Ω₂ → ℝ) : Ω₁ × Ω₂ → ℝ := fun ω => P₁ ω.1 * P₂ ω.2

variable {P₁ : Ω₁ → ℝ} {P₂ : Ω₂ → ℝ}

lemma sum_prodW (P₁ : Ω₁ → ℝ) (P₂ : Ω₂ → ℝ) :
    ∑ ω, prodW P₁ P₂ ω = (∑ ω, P₁ ω) * ∑ ω, P₂ ω := by
  rw [Fintype.sum_prod_type, sum_mul_sum]; rfl

lemma prodW_nonneg (h1 : ∀ ω, 0 ≤ P₁ ω) (h2 : ∀ ω, 0 ≤ P₂ ω) (ω : Ω₁ × Ω₂) :
    0 ≤ prodW P₁ P₂ ω := mul_nonneg (h1 _) (h2 _)

lemma mass_prodW_pair (X : Ω₁ → α) (Y : Ω₂ → β) (x : α) (y : β) :
    mass (prodW P₁ P₂) (fun ω => (X ω.1, Y ω.2)) (x, y) = mass P₁ X x * mass P₂ Y y := by
  simp only [mass, sum_filter, Fintype.sum_prod_type, prodW, Prod.mk.injEq, sum_mul_sum]
  refine sum_congr rfl fun ω₁ _ => sum_congr rfl fun ω₂ _ => ?_
  by_cases h1 : X ω₁ = x <;> by_cases h2 : Y ω₂ = y <;> simp [h1, h2]

lemma mass_prodW_fst (h2 : ∑ ω, P₂ ω = 1) (X : Ω₁ → α) (x : α) :
    mass (prodW P₁ P₂) (fun ω => X ω.1) x = mass P₁ X x := by
  simp only [mass, sum_filter, Fintype.sum_prod_type, prodW]
  refine sum_congr rfl fun ω₁ _ => ?_
  by_cases h : X ω₁ = x
  · simp only [h, if_true, ← mul_sum, h2, mul_one]
  · simp [h]

lemma mass_prodW_snd (h1 : ∑ ω, P₁ ω = 1) (Y : Ω₂ → β) (y : β) :
    mass (prodW P₁ P₂) (fun ω => Y ω.2) y = mass P₂ Y y := by
  simp only [mass, sum_filter, Fintype.sum_prod_type, prodW]
  rw [sum_comm]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : Y ω₂ = y
  · simp only [h, if_true, ← sum_mul, h1, one_mul]
  · simp [h]

lemma ent_prodW_fst (h2 : ∑ ω, P₂ ω = 1) (X : Ω₁ → α) :
    ent (prodW P₁ P₂) (fun ω => X ω.1) = ent P₁ X := by
  rw [ent_eq, ent_eq, Fintype.sum_prod_type]
  simp only [mass_prodW_fst h2, prodW]
  refine sum_congr rfl fun ω₁ _ => ?_
  rw [← sum_mul, ← mul_sum, h2, mul_one]

lemma ent_prodW_snd (h1 : ∑ ω, P₁ ω = 1) (Y : Ω₂ → β) :
    ent (prodW P₁ P₂) (fun ω => Y ω.2) = ent P₂ Y := by
  rw [ent_eq, ent_eq, Fintype.sum_prod_type, sum_comm]
  simp only [mass_prodW_snd h1, prodW]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [← sum_mul, ← sum_mul, h1, one_mul]

/-- Entropy is additive over independent coordinates. -/
theorem ent_prodW_pair (hP1 : ∀ ω, 0 ≤ P₁ ω) (hP2 : ∀ ω, 0 ≤ P₂ ω)
    (h1 : ∑ ω, P₁ ω = 1) (h2 : ∑ ω, P₂ ω = 1) (X : Ω₁ → α) (Y : Ω₂ → β) :
    ent (prodW P₁ P₂) (fun ω => (X ω.1, Y ω.2)) = ent P₁ X + ent P₂ Y := by
  rw [← ent_prodW_fst h2 X, ← ent_prodW_snd h1 Y, ent_eq, ent_eq, ent_eq, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [mass_prodW_pair, mass_prodW_fst h2, mass_prodW_snd h1]
  rcases (hP1 ω.1).lt_or_eq with p1 | p1
  · rcases (hP2 ω.2).lt_or_eq with p2 | p2
    · rw [log_mul (mass_pos hP1 p1).ne' (mass_pos hP2 p2).ne']; ring
    · simp [prodW, ← p2]
  · simp [prodW, ← p1]

/-- A conditional count bounds the conditional entropy. -/
theorem ent_pr_le_add_log {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β}
    (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {K : ℕ} (hK : 0 < K) (S : β → Finset α)
    (hS : ∀ b, (S b).card ≤ K) (hXY : ∀ ω, 0 < P ω → X ω ∈ S (Y ω)) :
    ent P (pr X Y) ≤ ent P Y + log K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hc := ent_le_cross (X := pr X Y) hP h1 (fun p => mass P Y p.2 / K)
    (fun ω h => div_pos (mass_pos hP h) hK') (by
      set B := (univ.image Y).biUnion (fun y => (S y).image (fun x => (x, y)))
      calc ∑ p ∈ (univ.filter fun ω => 0 < P ω).image (pr X Y), mass P Y p.2 / K
          ≤ ∑ p ∈ B, mass P Y p.2 / K := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
              div_nonneg (mass_nonneg hP _) hK'.le
            obtain ⟨ω, hω, rfl⟩ := mem_image.mp hp
            exact mem_biUnion.mpr ⟨Y ω, mem_image_of_mem Y (mem_univ _),
              mem_image.mpr ⟨X ω, hXY ω (mem_filter.mp hω).2, rfl⟩⟩
        _ = ∑ y ∈ univ.image Y, ∑ p ∈ (S y).image (fun x => (x, y)), mass P Y p.2 / K := by
            refine sum_biUnion fun y _ y' _ hne => Finset.disjoint_left.mpr fun q hq hq' => ?_
            obtain ⟨x, _, rfl⟩ := mem_image.mp hq
            obtain ⟨x', _, he⟩ := mem_image.mp hq'
            exact hne (Prod.mk.inj he).2.symm
        _ ≤ ∑ y ∈ univ.image Y, mass P Y y := by
            refine sum_le_sum fun y _ => ?_
            rw [sum_image (fun x _ x' _ h => (Prod.mk.inj h).1)]
            simp only [sum_const, nsmul_eq_mul]
            rw [mul_div_assoc', div_le_iff₀ hK', mul_comm]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS y) (mass_nonneg hP y)
        _ = 1 := by rw [sum_mass, h1])
  refine hc.trans_eq ?_
  rw [ent_eq P Y]
  have : ∑ ω, P ω * -log (mass P Y (pr X Y ω).2 / K) =
      ∑ ω, (P ω * -log (mass P Y (Y ω)) + P ω * log K) := by
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP ω).lt_or_eq with h | h
    · simp only [pr]; rw [log_div (mass_pos hP h).ne' hK'.ne']; ring
    · rw [← h]; simp
  rw [this, sum_add_distrib, ← sum_mul, h1, one_mul]

/-! ## Words of independent letters -/

variable [Fintype α]

/-- Product weights on words of length `n`. -/
def iidP (p : α → ℝ) (n : ℕ) (ω : Fin n → α) : ℝ := ∏ i, p (ω i)

variable {p : α → ℝ}

lemma iidP_nonneg (hp : ∀ a, 0 ≤ p a) (n : ℕ) (ω : Fin n → α) : 0 ≤ iidP p n ω :=
  prod_nonneg fun i _ => hp _

lemma iidP_sum (hp1 : ∑ a, p a = 1) (n : ℕ) : ∑ ω, iidP p n ω = 1 := by
  simp only [iidP]
  rw [← Fintype.prod_sum (fun _ a => p a)]
  simp [hp1]

/-- Splitting a word into two consecutive blocks. -/
def appendEquiv (n m : ℕ) (α : Type*) : (Fin n → α) × (Fin m → α) ≃ (Fin (n+m) → α) where
  toFun q := Fin.append q.1 q.2
  invFun ω := (fun i => ω (Fin.castAdd m i), fun j => ω (Fin.natAdd n j))
  left_inv q := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv ω := Fin.append_castAdd_natAdd

lemma iidP_append (n m : ℕ) (q : (Fin n → α) × (Fin m → α)) :
    iidP p (n+m) (appendEquiv n m α q) = prodW (iidP p n) (iidP p m) q := by
  simp only [iidP, appendEquiv, Equiv.coe_fn_mk, prodW, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right]

/-- Entropy over words of length `n+m` computed on the two blocks. -/
lemma ent_iid_append (n m : ℕ) (X : (Fin (n+m) → α) → β) :
    ent (iidP p (n+m)) X =
      ent (prodW (iidP p n) (iidP p m)) (fun q => X (appendEquiv n m α q)) := by
  rw [← ent_equiv (appendEquiv n m α) (iidP p (n+m)) X]
  congr 1
  funext q
  exact iidP_append n m q

lemma ent_eq_zero_of_const {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {X : Ω → β}
    (h1 : ∑ ω, P ω = 1) (hX : ∀ ω ω', X ω = X ω') : ent P X = 0 := by
  rw [ent_eq]
  have : ∀ ω, mass P X (X ω) = 1 := fun ω => by
    rw [mass, filter_true_of_mem (fun ω' _ => hX ω' ω), h1]
  simp [this]

lemma ent_id_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Ω → ℝ) :
    ent P id = ∑ ω, negMulLog (P ω) := by
  rw [ent, image_id]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  rw [mass]
  have : univ.filter (fun ω' : Ω => id ω' = ω) = {ω} := by ext; simp
  rw [this, sum_singleton]

/-- Entropy of a word of `n` independent letters. -/
theorem ent_iid_word (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (n : ℕ) :
    ent (iidP p n) id = n * ∑ a, negMulLog (p a) := by
  induction n with
  | zero =>
    rw [ent_eq_zero_of_const (X := (id : (Fin 0 → α) → (Fin 0 → α))) (iidP_sum hp1 0)
      (fun x y => Subsingleton.elim x y)]; simp
  | succ n ih =>
    rw [ent_iid_append n 1]
    have hinj : ent (prodW (iidP p n) (iidP p 1)) (fun q => id (appendEquiv n 1 α q)) =
        ent (prodW (iidP p n) (iidP p 1)) (fun q => (id q.1, id q.2)) :=
      ent_congr fun x y => by
        constructor
        · intro h; have := (appendEquiv n 1 α).injective h; simp [this]
        · intro h; simp only [id, Prod.mk.injEq] at h; rw [Prod.ext h.1 h.2]
    rw [hinj, ent_prodW_pair (iidP_nonneg hp n) (iidP_nonneg hp 1) (iidP_sum hp1 n)
      (iidP_sum hp1 1), ih]
    have h1 : ent (iidP p 1) (id : (Fin 1 → α) → (Fin 1 → α)) = ∑ a, negMulLog (p a) := by
      set e := (Equiv.funUnique (Fin 1) α).symm
      rw [← ent_equiv e (iidP p 1) id]
      have hpe : iidP p 1 ∘ e = p := by funext a; simp [iidP, e]
      rw [hpe, show (id ∘ e : α → (Fin 1 → α)) = e ∘ id from rfl, ent_comp_injective e.injective,
        ent_id_eq]
    rw [h1]; push_cast; ring

end Okamoto.Info
