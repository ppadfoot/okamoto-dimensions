import Okamoto.PairTools

/-! # One stage of the deterministic refinement (Section 3)

Take `k` independent copies, their exact sum `Y`, their parent labels and their
child labels around arbitrary centres `z`. Given the sum and the parents, the
children cost at most `k(3 + k log 5)` times the probability of an exception
`|A - z| ≥ s/16k`. Two exceptions are flagged (entropy `h₂(q) ≤ 3√q ≤ 3t`); with at
most one exception, a non-central child would move the sum by more than `s/8`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset

variable {Ω γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq γ] {P : Ω → ℝ} {k : ℕ}

/-- Indicator of an exception at distance `r` from the centre of the cell. -/
def excR (A : Ω → ℝ) (L : Ω → γ) (z : γ → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  if r ≤ |A ω - z (L ω)| then 1 else 0

/-- Child index of a point in its cell. -/
def chI (A : Ω → ℝ) (L : Ω → γ) (z : γ → ℝ) (s : ℝ) (ω : Ω) : Fin 5 := childIdx (z (L ω)) s (A ω)

/-- Number of exceptional copies. -/
def nexN (A : Ω → ℝ) (L : Ω → γ) (z : γ → ℝ) (r : ℝ) (w : Fin k → Ω) : ℕ :=
  (univ.filter fun i => r ≤ |A (w i) - z (L (w i))|).card

lemma sum_excR (A : Ω → ℝ) (L : Ω → γ) (z : γ → ℝ) (r : ℝ) (w : Fin k → Ω) :
    ∑ i, excR A L z r (w i) = nexN A L z r w := by
  unfold excR nexN; rw [sum_boole]

variable (A : Ω → ℝ) (L : Ω → γ) (z : γ → ℝ)

/-- With at most one exception and the sum within `s/8` of the sum of centres, all
children are central. -/
lemma all_central {s : ℝ} (hs : 0 < s) (hk : 1 ≤ k) (w : Fin k → Ω)
    (hF : nexN A L z (s / (16 * k)) w < 2) (hB : |∑ i, A (w i) - ∑ i, z (L (w i))| < s / 8) :
    ∀ i, chI A L z s (w i) = 2 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set r := s / (16 * k) with hr
  have hkr : (k:ℝ) * r = s / 16 := by rw [hr]; field_simp
  have hr0 : 0 < r := by positivity
  have hrs : r ≤ s / 16 := by
    have : (1:ℝ) * r ≤ k * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hr0.le
    linarith
  intro i
  unfold chI
  apply childIdx_central hs.le
  set E := univ.filter fun j : Fin k => r ≤ |A (w j) - z (L (w j))|
  by_cases hi : i ∈ E
  · have hcard : E.card ≤ 1 := by
      have h' : nexN A L z r w = E.card := rfl
      omega
    have hothers : ∀ j ∈ univ.erase i, |A (w j) - z (L (w j))| < r := by
      intro j hj
      by_contra hc; push Not at hc
      have hjE : j ∈ E := mem_filter.mpr ⟨mem_univ j, hc⟩
      exact (ne_of_mem_erase hj) (Finset.card_le_one.mp hcard j hjE i hi)
    set d : Fin k → ℝ := fun j => A (w j) - z (L (w j))
    have hsum : ∑ j, d j = ∑ j, A (w j) - ∑ j, z (L (w j)) := by simp only [d, sum_sub_distrib]
    have hsplit := add_sum_erase univ d (mem_univ i)
    have hle : |∑ j ∈ univ.erase i, d j| ≤ (k - 1) * r := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ univ.erase i, |d j| ≤ ∑ _j ∈ univ.erase i, r :=
            sum_le_sum fun j hj => (hothers j hj).le
        _ = (k - 1) * r := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
              nsmul_eq_mul]; push_cast [Nat.cast_sub hk]; ring
    have hdi : d i = (∑ j, A (w j) - ∑ j, z (L (w j))) - ∑ j ∈ univ.erase i, d j := by
      rw [← hsum, ← hsplit]; ring
    calc |A (w i) - z (L (w i))| = |d i| := rfl
      _ ≤ |∑ j, A (w j) - ∑ j, z (L (w j))| + |∑ j ∈ univ.erase i, d j| := by
          rw [hdi]; exact abs_sub _ _
      _ < s / 8 + (k - 1) * r := by linarith
      _ ≤ s / 4 := by nlinarith
  · have : ¬ r ≤ |A (w i) - z (L (w i))| := fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)
    push Not at this; linarith

/-- With no exception the sum is within `s/16` of the sum of centres. -/
lemma sum_close_of_none {s : ℝ} (hs : 0 < s) (hk : 1 ≤ k) (w : Fin k → Ω)
    (h0 : nexN A L z (s / (16 * k)) w = 0) :
    |∑ i, A (w i) - ∑ i, z (L (w i))| < s / 8 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hall : ∀ i, |A (w i) - z (L (w i))| < s / (16 * k) := by
    intro i; by_contra hc; push Not at hc
    unfold nexN at h0
    rw [card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 (mem_univ i) hc
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  calc ∑ i, |A (w i) - z (L (w i))| < ∑ _i : Fin k, s / (16 * k) := sum_lt_sum_of_nonempty hne
        fun i _ => hall i
    _ = s / 16 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    _ < s / 8 := by linarith

/-- Second moment of the number of exceptions under a product law. -/
lemma flag_le_sq (Q : Fin k → Ω → ℝ) (hQ : ∀ i ω, 0 ≤ Q i ω) (hQ1 : ∀ i, ∑ ω, Q i ω = 1)
    (r : ℝ) :
    ∑ w : Fin k → Ω, (∏ i, Q i (w i)) * (if 2 ≤ nexN A L z r w then 1 else 0) ≤
      (∑ w : Fin k → Ω, (∏ i, Q i (w i)) * (nexN A L z r w : ℝ)) ^ 2 := by
  set e := excR A L z r
  set p : Fin k → ℝ := fun i => ∑ ω, Q i ω * e ω
  have he01 : ∀ ω, e ω * e ω = e ω := fun ω => by simp only [e, excR]; split_ifs <;> norm_num
  have hW : ∀ w : Fin k → Ω, 0 ≤ ∏ i, Q i (w i) := fun w => prod_nonneg fun i _ => hQ i _
  have hmean : ∑ w : Fin k → Ω, (∏ i, Q i (w i)) * (nexN A L z r w : ℝ) = ∑ i, p i := by
    simp_rw [← sum_excR, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_prod_one Q hQ1 i e
  have hind : ∀ w : Fin k → Ω, (if 2 ≤ nexN A L z r w then (1:ℝ) else 0) ≤
      (nexN A L z r w : ℝ) ^ 2 - nexN A L z r w := by
    intro w
    set n := nexN A L z r w
    split_ifs with h
    · have : (2:ℝ) ≤ n := by exact_mod_cast h
      nlinarith
    · have : n ≤ 1 := by omega
      interval_cases n <;> norm_num
  have hsq : ∀ w : Fin k → Ω, (nexN A L z r w : ℝ) ^ 2 - nexN A L z r w =
      ∑ i₀, ∑ i₁ ∈ univ.erase i₀, e (w i₀) * e (w i₁) := by
    intro w
    rw [← sum_excR, sq, sum_mul_sum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i₀ _ => ?_
    rw [← add_sum_erase univ _ (mem_univ i₀), he01]; ring
  have hpair : ∑ w : Fin k → Ω, (∏ i, Q i (w i)) *
      (∑ i₀, ∑ i₁ ∈ univ.erase i₀, e (w i₀) * e (w i₁)) =
      ∑ i₀, ∑ i₁ ∈ univ.erase i₀, p i₀ * p i₁ := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i₀ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i₁ hi₁ => ?_
    exact sum_prod_two Q hQ1 (Ne.symm (ne_of_mem_erase hi₁)) e
  have hp0 : ∀ i, 0 ≤ p i := fun i => sum_nonneg fun ω _ => mul_nonneg (hQ i ω)
    (by simp only [e, excR]; split_ifs <;> norm_num)
  calc ∑ w : Fin k → Ω, (∏ i, Q i (w i)) * (if 2 ≤ nexN A L z r w then 1 else 0)
      ≤ ∑ w : Fin k → Ω, (∏ i, Q i (w i)) *
          (∑ i₀, ∑ i₁ ∈ univ.erase i₀, e (w i₀) * e (w i₁)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ((hind w).trans_eq (hsq w)) (hW w)
    _ = ∑ i₀, ∑ i₁ ∈ univ.erase i₀, p i₀ * p i₁ := hpair
    _ ≤ ∑ i₀, ∑ i₁, p i₀ * p i₁ :=
        sum_le_sum fun i₀ _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun i₁ _ _ => mul_nonneg (hp0 i₀) (hp0 i₁)
    _ = (∑ w : Fin k → Ω, (∏ i, Q i (w i)) * (nexN A L z r w : ℝ)) ^ 2 := by
        rw [hmean, sq, sum_mul_sum]

/-- **One stage**: given the sum and the parents, the children of `k` copies cost at
most `k (3 + k log 5)` times the probability of an exception. -/
theorem stage_bound (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s) (hk : 1 ≤ k) :
    ent (iidP P k) (pr (fun w : Fin k → Ω => fun i => (L (w i), chI A L z s (w i)))
        (fun w => ∑ i, A (w i))) -
      ent (iidP P k) (pr (fun w : Fin k → Ω => fun i => L (w i)) (fun w => ∑ i, A (w i))) ≤
      k * (3 + k * log 5) * ∑ ω, P ω * excR A L z (s / (16 * k)) ω := by
  classical
  set r := s / (16 * k) with hr
  set W := iidP P k
  have hW : ∀ w, 0 ≤ W w := iidP_nonneg hP k
  have hW1 : ∑ w, W w = 1 := iidP_sum h1 k
  set Pn := fun w : Fin k → Ω => fun i => (L (w i), chI A L z s (w i))
  set Pj := fun w : Fin k → Ω => fun i => L (w i)
  set Y := fun w : Fin k → Ω => ∑ i, A (w i)
  set Fl : (Fin k → Ω) → Bool := fun w => decide (2 ≤ nexN A L z r w)
  set Z := pr Y Pj
  set Ex := ∑ ω, P ω * excR A L z r ω
  have ea : ent W (pr Pn Y) = ent W (pr Pn Z) := ent_congr fun w w' => by
    simp only [pr, Prod.mk.injEq, Z, Pn, Pj, Y]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      funext i; exact congrArg Prod.fst (congrFun h1 i)
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  have eb : ent W (pr Pj Y) = ent W Z := ent_pr_comm W Pj Y
  have hb : ent W (pr Pn Z) ≤ ent W (pr Pn (pr Z Fl)) :=
    ent_comp_le (X := pr Pn (pr Z Fl)) hW (fun x => (x.1, x.2.1))
  set K : (ℝ × (Fin k → γ)) × Bool → ℕ := fun x =>
    if x.2 = false ∧ |x.1.1 - ∑ i, z (x.1.2 i)| < s / 8 then 1 else 5 ^ k
  set Sx : (ℝ × (Fin k → γ)) × Bool → Finset (Fin k → γ × Fin 5) := fun x =>
    if x.2 = false ∧ |x.1.1 - ∑ i, z (x.1.2 i)| < s / 8 then {fun i => (x.1.2 i, (2 : Fin 5))}
    else univ.image (fun c : Fin k → Fin 5 => fun i => (x.1.2 i, c i))
  have hc := ent_pr_le_add_sum_log (X := Pn) (Y := pr Z Fl) hW hW1 K
    (fun x => by simp only [K]; split_ifs <;> positivity) Sx
    (fun x => by
      simp only [Sx, K]
      split_ifs
      · simp
      · exact card_image_le.trans (by simp))
    (fun w _ => by
      simp only [pr, Z, Sx]
      split_ifs with hcnd
      · rw [mem_singleton]
        have hF : nexN A L z r w < 2 := by
          have := hcnd.1; simp only [Fl, decide_eq_false_iff_not] at this; omega
        have hall := all_central A L z hs hk w hF hcnd.2
        funext i; exact Prod.ext rfl (hall i)
      · exact mem_image.mpr ⟨fun i => chI A L z s (w i), mem_univ _, rfl⟩)
  have hd := ent_submod (X := Y) (Y := Pj) (Z := Fl) hW hW1
  have ed : ent W (pr Z Fl) = ent W (pr Y (pr Pj Fl)) := ent_congr fun w w' => by
    simp only [pr, Z, Prod.mk.injEq, and_assoc]
  have he := sum_mass_ent_condP (C := Pj) hW Fl
  -- conditional flags
  have hf : ∀ c, mass W Pj c * ent (condP W Pj c) Fl ≤
      3 * (mass W Pj c * ∑ w, condP W Pj c w * (nexN A L z r w : ℝ)) := by
    intro c
    rcases (mass_nonneg (X := Pj) hW c).lt_or_eq with hm | hm
    · set Q : Fin k → Ω → ℝ := fun i => condP P L (c i)
      have hcond : ∀ w, condP W Pj c w = ∏ i, Q i (w i) := fun w => condP_iid_coord L c w
      have hprod : mass W Pj c = ∏ i, mass P L (c i) := mass_iid_coord L c
      have hmi : ∀ i, mass P L (c i) ≠ 0 := fun i => by
        have : ∏ i, mass P L (c i) ≠ 0 := by rw [← hprod]; exact hm.ne'
        exact (prod_ne_zero_iff.mp this) i (mem_univ i)
      have hQ1 : ∀ i, ∑ ω, Q i ω = 1 := fun i => condP_sum _ (hmi i)
      have hQ : ∀ i ω, 0 ≤ Q i ω := fun i ω => condP_nonneg hP _ _
      have hC1 : ∑ w, condP W Pj c w = 1 := condP_sum c hm.ne'
      have hC0 : ∀ w, 0 ≤ condP W Pj c w := condP_nonneg hW c
      set q := mass (condP W Pj c) Fl true
      set t := ∑ w, condP W Pj c w * (nexN A L z r w : ℝ)
      have hq : q = ∑ w, condP W Pj c w * (if 2 ≤ nexN A L z r w then 1 else 0) := by
        simp only [q]
        rw [mass_eq_sum_ind]
        refine sum_congr rfl fun w _ => ?_
        simp only [Fl, decide_eq_true_iff]
      have hqt : q ≤ t ^ 2 := by
        rw [hq]; simp only [t, hcond]; exact flag_le_sq A L z Q hQ hQ1 r
      have hq0 : 0 ≤ q := mass_nonneg hC0 true
      have hq1 : q ≤ 1 := (mass_le_total hC0 true).trans hC1.le
      have ht0 : 0 ≤ t := sum_nonneg fun w _ => mul_nonneg (hC0 w) (Nat.cast_nonneg _)
      have hsq : sqrt q ≤ t := by
        calc sqrt q ≤ sqrt (t ^ 2) := sqrt_le_sqrt hqt
          _ = t := sqrt_sq ht0
      rw [ent_bool hC1 Fl]
      have := binEnt_le hq0 hq1
      have h3 : negMulLog q + negMulLog (1 - q) ≤ 3 * t := by linarith
      calc mass W Pj c * (negMulLog q + negMulLog (1 - q)) ≤ mass W Pj c * (3 * t) :=
            mul_le_mul_of_nonneg_left h3 hm.le
        _ = 3 * (mass W Pj c * t) := by ring
    · rw [← hm]; simp
  -- total expectation
  have hg : ∀ g : (Fin k → Ω) → ℝ, ∑ c ∈ univ.image Pj, mass W Pj c *
      ∑ w, condP W Pj c w * g w = ∑ w, W w * g w := by
    intro g
    calc ∑ c ∈ univ.image Pj, mass W Pj c * ∑ w, condP W Pj c w * g w
        = ∑ c ∈ univ.image Pj, ∑ w, (if Pj w = c then W w * g w else 0) := by
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [← mul_assoc, mass_mul_condP hW]; split_ifs <;> simp
      _ = ∑ w, W w * g w := by
          rw [sum_comm]
          refine sum_congr rfl fun w _ => ?_
          rw [sum_ite_eq, if_pos (mem_image_of_mem Pj (mem_univ w))]
  have hg2 : ∑ w, W w * (nexN A L z r w : ℝ) = k * Ex := by
    simp_rw [← sum_excR, mul_sum]
    rw [sum_comm]
    have : ∀ i : Fin k, ∑ w : Fin k → Ω, W w * excR A L z r (w i) = Ex := fun i =>
      sum_prod_one (fun _ => P) (fun _ => h1) i (excR A L z r)
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the cost of the children
  have hh : ∑ w, W w * log (K (pr Z Fl w)) ≤ k * log 5 * ∑ w, W w * (nexN A L z r w : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    have hl5 : 0 < log 5 := log_pos (by norm_num)
    simp only [K, pr, Z]
    split_ifs with hcnd
    · simp only [Nat.cast_one, log_one, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hl5.le) (mul_nonneg (hW w) (Nat.cast_nonneg _))
    · have hn : 1 ≤ nexN A L z r w := by
        by_contra hn0
        have h0 : nexN A L z r w = 0 := by omega
        apply hcnd
        refine ⟨?_, sum_close_of_none A L z hs hk w h0⟩
        simp [Fl, h0]
      have hn' : (1:ℝ) ≤ nexN A L z r w := by exact_mod_cast hn
      rw [Nat.cast_pow, log_pow]; push_cast
      have := hW w
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hl5.le) (hW w)]
  -- combine
  have hfs := sum_le_sum fun c (_ : c ∈ univ.image Pj) => hf c
  rw [← mul_sum, hg] at hfs
  rw [he] at hfs
  rw [hg2] at hfs hh
  rw [ea, eb]
  have : ent W (pr Pn (pr Z Fl)) ≤ ent W (pr Z Fl) + ∑ w, W w * log (K (pr Z Fl w)) := hc
  rw [ed] at this
  have hpr : ent W (pr Y Pj) = ent W Z := rfl
  nlinarith

end
end Okamoto.Info
