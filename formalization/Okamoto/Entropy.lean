import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-! # Shannon entropy of finite random variables

A random variable is a function `X : Ω → α` on a finite sample space with
weights `P : Ω → ℝ`. Entropy is in nats, with `0 log 0 = 0`. The basic tool is
the cross-entropy (Gibbs) inequality `ent_le_cross`, from which subadditivity,
the logarithmic count bound and submodularity follow. -/

namespace Okamoto.Info
open Real Finset

variable {Ω Ω' α β γ : Type*} [Fintype Ω] [Fintype Ω']
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Mass of the event `X = a`. -/
def mass (P : Ω → ℝ) (X : Ω → α) (a : α) : ℝ := ∑ ω ∈ univ.filter (fun ω => X ω = a), P ω

/-- Shannon entropy in nats. -/
noncomputable def ent (P : Ω → ℝ) (X : Ω → α) : ℝ :=
  ∑ a ∈ univ.image X, negMulLog (mass P X a)

/-- Pair of random variables. -/
def pr (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

variable {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

theorem sum_fiber_on (s : Finset Ω) (P : Ω → ℝ) (X : Ω → α) (F : α → ℝ) :
    ∑ ω ∈ s, P ω * F (X ω) =
      ∑ a ∈ s.image X, (∑ ω ∈ s.filter (fun ω => X ω = a), P ω) * F a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image X) (g := X)
    (fun ω hω => mem_image_of_mem X hω)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.mp hω).2]

theorem sum_fiber (P : Ω → ℝ) (X : Ω → α) (F : α → ℝ) :
    ∑ ω, P ω * F (X ω) = ∑ a ∈ univ.image X, mass P X a * F a :=
  sum_fiber_on univ P X F

theorem ent_eq (P : Ω → ℝ) (X : Ω → α) :
    ent P X = ∑ ω, P ω * -log (mass P X (X ω)) := by
  rw [sum_fiber P X (fun a => -log (mass P X a)), ent]
  refine sum_congr rfl fun a _ => ?_
  rw [negMulLog]; ring

theorem sum_mass (P : Ω → ℝ) (X : Ω → α) : ∑ a ∈ univ.image X, mass P X a = ∑ ω, P ω := by
  have := sum_fiber P X (fun _ => 1)
  simp only [mul_one] at this
  exact this.symm

theorem mass_nonneg (hP : ∀ ω, 0 ≤ P ω) (a : α) : 0 ≤ mass P X a :=
  sum_nonneg fun ω _ => hP ω

theorem le_mass (hP : ∀ ω, 0 ≤ P ω) (ω : Ω) : P ω ≤ mass P X (X ω) :=
  single_le_sum (f := P) (fun ω _ => hP ω) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

theorem mass_pos (hP : ∀ ω, 0 ≤ P ω) {ω : Ω} (h : 0 < P ω) : 0 < mass P X (X ω) :=
  h.trans_le (le_mass hP ω)

theorem mass_le_total (hP : ∀ ω, 0 ≤ P ω) (a : α) : mass P X a ≤ ∑ ω, P ω :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hP ω

theorem mass_le_comp (hP : ∀ ω, 0 ≤ P ω) (f : α → β) (ω : Ω) :
    mass P X (X ω) ≤ mass P (f ∘ X) (f (X ω)) := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hP ω
  intro ω' h
  simp only [mem_filter, mem_univ, true_and, Function.comp] at h ⊢
  rw [h]

/-- Entropy does not increase under functions. -/
theorem ent_comp_le (hP : ∀ ω, 0 ≤ P ω) (f : α → β) : ent P (f ∘ X) ≤ ent P X := by
  rw [ent_eq, ent_eq]
  refine sum_le_sum fun ω _ => ?_
  rcases (hP ω).lt_or_eq with h | h
  · refine mul_le_mul_of_nonneg_left ?_ (hP ω)
    exact neg_le_neg (log_le_log (mass_pos hP h) (mass_le_comp hP f ω))
  · rw [← h]; simp

/-- Entropy depends only on the partition into fibres. -/
theorem ent_congr {X' : Ω → β} (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') :
    ent P X = ent P X' := by
  rw [ent_eq, ent_eq]
  refine sum_congr rfl fun ω _ => ?_
  congr 3
  refine sum_congr ?_ fun _ _ => rfl
  ext ω'
  simp only [mem_filter, mem_univ, true_and]
  exact h ω' ω

theorem ent_comp_injective {f : α → β} (hf : Function.Injective f) :
    ent P (f ∘ X) = ent P X :=
  ent_congr fun ω ω' => ⟨fun h => hf h, fun h => by simp [Function.comp, h]⟩

theorem ent_nonneg (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) : 0 ≤ ent P X := by
  rw [ent]
  refine sum_nonneg fun a _ => negMulLog_nonneg (mass_nonneg hP a) ?_
  exact (mass_le_total hP a).trans h1.le

/-- Reindexing the sample space. -/
theorem ent_equiv (e : Ω' ≃ Ω) (P : Ω → ℝ) (X : Ω → α) :
    ent (P ∘ e) (X ∘ e) = ent P X := by
  rw [ent_eq, ent_eq]
  rw [← Equiv.sum_comp e (fun ω => P ω * -log (mass P X (X ω)))]
  refine sum_congr rfl fun ω' _ => ?_
  simp only [Function.comp]
  congr 3
  simp only [mass, sum_filter]
  exact Equiv.sum_comp e (fun ω => if X ω = X (e ω') then P ω else 0)

/-! ## The cross-entropy inequality -/

/-- Gibbs inequality: entropy is at most the cross entropy with any
subprobability `Q` that is positive where `X` has positive mass. -/
theorem ent_le_cross (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (Q : α → ℝ)
    (hQ : ∀ ω, 0 < P ω → 0 < Q (X ω))
    (hsum : ∑ a ∈ (univ.filter fun ω => 0 < P ω).image X, Q a ≤ 1) :
    ent P X ≤ ∑ ω, P ω * -log (Q (X ω)) := by
  set S := univ.filter fun ω => 0 < P ω
  have hout : ∀ ω, ω ∉ S → P ω = 0 := fun ω h =>
    le_antisymm (not_lt.mp fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)) (hP ω)
  have key : ∀ F : Ω → ℝ, ∑ ω, P ω * F ω = ∑ ω ∈ S, P ω * F ω := fun F =>
    (sum_subset (subset_univ S) fun ω _ h => by rw [hout ω h, zero_mul]).symm
  -- mass agrees with the fibre sum over `S`
  have hm : ∀ a, ∑ ω ∈ S.filter (fun ω => X ω = a), P ω = mass P X a := by
    intro a
    rw [mass]
    refine sum_subset (filter_subset_filter _ (subset_univ S)) fun ω h h' => ?_
    exact hout ω fun hS => h' (mem_filter.mpr ⟨hS, (mem_filter.mp h).2⟩)
  rw [ent_eq]
  have step : ∀ ω ∈ S, P ω * -log (mass P X (X ω)) ≤
      P ω * -log (Q (X ω)) + P ω * (Q (X ω) / mass P X (X ω) - 1) := by
    intro ω hω
    have hp : 0 < P ω := (mem_filter.mp hω).2
    have hmω := mass_pos (X := X) hP hp
    have hq := hQ ω hp
    have hl := log_le_sub_one_of_pos (div_pos hq hmω)
    rw [log_div hq.ne' hmω.ne'] at hl
    nlinarith
  rw [key, key]
  calc ∑ ω ∈ S, P ω * -log (mass P X (X ω))
      ≤ ∑ ω ∈ S, (P ω * -log (Q (X ω)) + P ω * (Q (X ω) / mass P X (X ω) - 1)) :=
        sum_le_sum step
    _ = ∑ ω ∈ S, P ω * -log (Q (X ω)) +
          (∑ a ∈ S.image X, Q a - ∑ ω ∈ S, P ω) := by
        rw [sum_add_distrib]
        congr 1
        rw [sum_fiber_on S P X (fun a => Q a / mass P X a - 1)]
        rw [show ∑ ω ∈ S, P ω = ∑ a ∈ S.image X, ∑ ω ∈ S.filter (fun ω => X ω = a), P ω by
          have := sum_fiber_on S P X (fun _ => 1)
          simpa only [mul_one] using this]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun a ha => ?_
        rw [hm a]
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp ha
        have hmω := mass_pos (X := X) hP (mem_filter.mp hω).2
        field_simp
    _ ≤ ∑ ω ∈ S, P ω * -log (Q (X ω)) := by
        have hS : ∑ ω ∈ S, P ω = 1 := by
          have := key (fun _ => 1); simp only [mul_one] at this; rw [← this, h1]
        linarith

/-! ## Consequences -/

theorem ent_le_log_card (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (s : Finset α)
    (hs : ∀ ω, 0 < P ω → X ω ∈ s) : ent P X ≤ log s.card := by
  have hne : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have : ∀ ω, P ω = 0 := fun ω =>
      le_antisymm (not_lt.mp fun h => by simpa [hn] using hs ω h) (hP ω)
    simp [this] at h1
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have := ent_le_cross (X := X) hP h1 (fun _ => 1 / (s.card : ℝ))
    (fun _ _ => by positivity) (by
      calc ∑ a ∈ (univ.filter fun ω => 0 < P ω).image X, 1 / (s.card : ℝ)
          ≤ ∑ a ∈ s, 1 / (s.card : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => by positivity
            obtain ⟨ω, hω, rfl⟩ := mem_image.mp ha
            exact hs ω (mem_filter.mp hω).2
        _ = 1 := by rw [sum_const, nsmul_eq_mul]; field_simp)
  simpa [log_div, ← sum_mul, h1, one_div, log_inv] using this

theorem mass_pr_marginal (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x ∈ univ.image X, mass P (pr X Y) (x, y) = mass P Y y := by
  rw [mass, ← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun ω => Y ω = y)
    (t := univ.image X) (g := X) (fun ω _ => mem_image_of_mem X (mem_univ ω))]
  refine sum_congr rfl fun x _ => ?_
  rw [mass, filter_filter]
  congr 1
  ext ω
  (simp only [mem_filter, mem_univ, true_and, pr, Prod.mk.injEq]) <;> tauto

theorem mass_pr_marginal' (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (x : α) :
    ∑ y ∈ univ.image Y, mass P (pr X Y) (x, y) = mass P X x := by
  rw [mass, ← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun ω => X ω = x)
    (t := univ.image Y) (g := Y) (fun ω _ => mem_image_of_mem Y (mem_univ ω))]
  refine sum_congr rfl fun y _ => ?_
  rw [mass, filter_filter]
  congr 1
  ext ω
  (simp only [mem_filter, mem_univ, true_and, pr, Prod.mk.injEq]) <;> tauto

/-- Subadditivity of entropy. -/
theorem ent_pr_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) :
    ent P (pr X Y) ≤ ent P X + ent P Y := by
  have hc := ent_le_cross (X := pr X Y) hP h1 (fun p => mass P X p.1 * mass P Y p.2)
    (fun ω h => mul_pos (mass_pos hP h) (mass_pos hP h)) (by
      calc ∑ p ∈ (univ.filter fun ω => 0 < P ω).image (pr X Y), mass P X p.1 * mass P Y p.2
          ≤ ∑ p ∈ univ.image X ×ˢ univ.image Y, mass P X p.1 * mass P Y p.2 := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
              mul_nonneg (mass_nonneg hP _) (mass_nonneg hP _)
            obtain ⟨ω, _, rfl⟩ := mem_image.mp hp
            exact mem_product.mpr ⟨mem_image_of_mem X (mem_univ _), mem_image_of_mem Y (mem_univ _)⟩
        _ = 1 := by rw [sum_product, ← sum_mul_sum, sum_mass, sum_mass, h1, one_mul])
  refine hc.trans_eq ?_
  rw [ent_eq P X, ent_eq P Y, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hP ω).lt_or_eq with h | h
  · simp only [pr]
    rw [log_mul (mass_pos hP h).ne' (mass_pos hP h).ne']; ring
  · rw [← h]; simp

theorem ent_le_pr (hP : ∀ ω, 0 ≤ P ω) : ent P X ≤ ent P (pr X Y) :=
  ent_comp_le (X := pr X Y) hP Prod.fst

theorem ent_le_pr' (hP : ∀ ω, 0 ≤ P ω) : ent P Y ≤ ent P (pr X Y) :=
  ent_comp_le (X := pr X Y) hP Prod.snd

/-- Submodularity: conditioning on more reduces entropy. -/
theorem ent_submod (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) :
    ent P (pr X (pr Y Z)) + ent P Y ≤ ent P (pr X Y) + ent P (pr Y Z) := by
  set Q : α × β × γ → ℝ := fun p =>
    mass P (pr X Y) (p.1, p.2.1) * mass P (pr Y Z) p.2 / mass P Y p.2.1
  have hc := ent_le_cross (X := pr X (pr Y Z)) hP h1 Q
    (fun ω h => div_pos (mul_pos (mass_pos (X := pr X Y) hP h) (mass_pos (X := pr Y Z) hP h))
      (mass_pos hP h)) (by
      calc ∑ p ∈ (univ.filter fun ω => 0 < P ω).image (pr X (pr Y Z)), Q p
          ≤ ∑ p ∈ univ.image X ×ˢ (univ.image Y ×ˢ univ.image Z), Q p := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
              div_nonneg (mul_nonneg (mass_nonneg hP _) (mass_nonneg hP _)) (mass_nonneg hP _)
            obtain ⟨ω, _, rfl⟩ := mem_image.mp hp
            exact mem_product.mpr ⟨mem_image_of_mem X (mem_univ _), mem_product.mpr
              ⟨mem_image_of_mem Y (mem_univ _), mem_image_of_mem Z (mem_univ _)⟩⟩
        _ = ∑ y ∈ univ.image Y, mass P Y y := by
            rw [sum_product]
            simp_rw [sum_product]
            rw [Finset.sum_comm (s := univ.image X) (t := univ.image Y)]
            refine sum_congr rfl fun y _ => ?_
            simp only [Q]
            rw [show (∑ x ∈ univ.image X, ∑ z ∈ univ.image Z,
                mass P (pr X Y) (x, y) * mass P (pr Y Z) (y, z) / mass P Y y) =
                (∑ x ∈ univ.image X, mass P (pr X Y) (x, y)) *
                  (∑ z ∈ univ.image Z, mass P (pr Y Z) (y, z)) / mass P Y y by
              rw [sum_mul_sum, sum_div]; refine sum_congr rfl fun _ _ => ?_; rw [sum_div]]
            rw [mass_pr_marginal, mass_pr_marginal']
            rcases (mass_nonneg (X := Y) hP y).lt_or_eq with h | h
            · field_simp
            · rw [← h]; simp
        _ = 1 := by rw [sum_mass, h1])
  have he : ∑ ω, P ω * -log (Q (pr X (pr Y Z) ω)) =
      ent P (pr X Y) + ent P (pr Y Z) - ent P Y := by
    rw [ent_eq P (pr X Y), ent_eq P (pr Y Z), ent_eq P Y, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP ω).lt_or_eq with h | h
    · simp only [Q, pr]
      have h1 := mass_pos (X := pr X Y) hP h
      have h2 := mass_pos (X := pr Y Z) hP h
      have h3 := mass_pos (X := Y) hP h
      simp only [pr] at h1 h2
      rw [log_div (mul_pos h1 h2).ne' h3.ne', log_mul h1.ne' h2.ne']; ring
    · rw [← h]; simp
  linarith

/-! ## Concavity in the law -/

theorem mass_mix {ι : Type*} (t : Finset ι) (w : ι → ℝ) (Pi : ι → Ω → ℝ) (a : α) :
    mass (fun ω => ∑ i ∈ t, w i * Pi i ω) X a = ∑ i ∈ t, w i * mass (Pi i) X a := by
  rw [mass, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mass, mul_sum]

theorem ent_mix_ge {ι : Type*} (t : Finset ι) (w : ι → ℝ) (Pi : ι → Ω → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hP : ∀ i ∈ t, ∀ ω, 0 ≤ Pi i ω) :
    ∑ i ∈ t, w i * ent (Pi i) X ≤ ent (fun ω => ∑ i ∈ t, w i * Pi i ω) X := by
  rw [ent]
  simp only [mass_mix, ent, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  have := concaveOn_negMulLog.le_map_sum (t := t) (w := w) (p := fun i => mass (Pi i) X a) hw hw1
    (fun i hi => Set.mem_Ici.mpr (mass_nonneg (hP i hi) a))
  simpa only [smul_eq_mul] using this

end Okamoto.Info
