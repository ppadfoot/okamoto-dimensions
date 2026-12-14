import Okamoto.TeleBlocks

/-! # The telescoping inequality (Section 3, display (3.9))

Condition on the letter counts `C` of the `b`-blocks of a word of length `n = bN`.
At each value of `C` apply (3.7) to `A = T_n` with `U = R T'_dp`, where `R` is the
common signed slope. Mixing over `C` gives `T_{n+dp}` back, so concavity yields,
before letting the depth `dp → ∞`,
`k (H(T_n | C) - 𝓗_ρ(T_{n+dp}) - log 2) ≤ N m^b log(k+1) + C_k Σ_j [G(s_j, T_{n+dp}) - E G(s_j e^{S_n}, T_dp)]`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset Filter Topology

section mixC
variable {Ω₁ Ω₂ γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq γ] {P₁ : Ω₁ → ℝ}
  {P₂ : Ω₂ → ℝ} (C : Ω₁ → γ)

lemma condP_prodW_fst (h2 : ∑ ω, P₂ ω = 1) (c : γ) (q : Ω₁ × Ω₂) :
    condP (prodW P₁ P₂) (fun q => C q.1) c q = prodW (condP P₁ C c) P₂ q := by
  have hm := mass_prodW_fst (P₁ := P₁) h2 C c
  show (if C q.1 = c then prodW P₁ P₂ q / mass (prodW P₁ P₂) (fun q => C q.1) c else 0) =
    (if C q.1 = c then P₁ q.1 / mass P₁ C c else 0) * P₂ q.2
  rw [hm]
  unfold prodW
  split_ifs <;> ring

lemma mass_congr_support {Ω α : Type*} [Fintype Ω] [DecidableEq α] {P : Ω → ℝ} {X X' : Ω → α}
    (h : ∀ q, P q ≠ 0 → X q = X' q) (x : α) : mass P X x = mass P X' x := by
  rw [mass_eq_sum_ind, mass_eq_sum_ind]
  refine sum_congr rfl fun q _ => ?_
  by_cases h0 : P q = 0
  · simp [h0]
  · rw [h q h0]

lemma image_fst_label (h2 : ∑ ω, P₂ ω = 1) :
    univ.image (fun q : Ω₁ × Ω₂ => C q.1) = univ.image C := by
  have hne : Nonempty Ω₂ := nonempty_of_sum h2
  ext c; simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨q.1, rfl⟩
  · rintro ⟨ω, rfl⟩; exact ⟨(ω, Classical.arbitrary Ω₂), rfl⟩

lemma avgEnt_cond_congr (h2 : ∑ ω, P₂ ω = 1) (Z : Ω₁ × Ω₂ → ℝ) (X : Ω₁ × Ω₂ → ℝ) (c : γ)
    (hX : ∀ q : Ω₁ × Ω₂, C q.1 = c → X q = Z q) (s : ℝ) :
    avgEnt (condP (prodW P₁ P₂) (fun q => C q.1) c) Z s = avgEnt (prodW (condP P₁ C c) P₂) X s := by
  rw [show condP (prodW P₁ P₂) (fun q => C q.1) c = prodW (condP P₁ C c) P₂ from
    funext (condP_prodW_fst C h2 c)]
  refine avgEnt_eq_of_law (mass_congr_support fun q hq => ?_) s
  have : condP P₁ C c q.1 ≠ 0 := fun h => hq (by simp [prodW, h])
  unfold condP at this
  split_ifs at this with hc
  · exact (hX q hc).symm
  · exact absurd rfl this

theorem avgEnt_mixC (hP1 : ∀ ω, 0 ≤ P₁ ω) (h1 : ∑ ω, P₁ ω = 1) (hP2 : ∀ ω, 0 ≤ P₂ ω)
    (h2 : ∑ ω, P₂ ω = 1) (Z : Ω₁ × Ω₂ → ℝ) (X : γ → Ω₁ × Ω₂ → ℝ)
    (hX : ∀ c q, C q.1 = c → X c q = Z q) {s : ℝ} (hs : 0 < s) :
    ∑ c ∈ univ.image C, mass P₁ C c * avgEnt (prodW (condP P₁ C c) P₂) (X c) s ≤
      avgEnt (prodW P₁ P₂) Z s := by
  have hP : ∀ q, 0 ≤ prodW P₁ P₂ q := prodW_nonneg hP1 hP2
  have hP1' : ∑ q, prodW P₁ P₂ q = 1 := by rw [sum_prodW, h1, h2, one_mul]
  rw [avgEnt_eq_mix (C := fun q : Ω₁ × Ω₂ => C q.1) hP hP1' Z hs, image_fst_label C h2]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Jinfo_nonneg hP hP1' hs))
  refine sum_congr rfl fun c _ => ?_
  rw [mass_prodW_fst h2 C c, avgEnt_cond_congr C h2 Z (X c) c (hX c) s]

theorem Gm_mixC (hP1 : ∀ ω, 0 ≤ P₁ ω) (h1 : ∑ ω, P₁ ω = 1) (hP2 : ∀ ω, 0 ≤ P₂ ω)
    (h2 : ∑ ω, P₂ ω = 1) (Z : Ω₁ × Ω₂ → ℝ) (X : γ → Ω₁ × Ω₂ → ℝ)
    (hX : ∀ c q, C q.1 = c → X c q = Z q) {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 < s) :
    ∑ c ∈ univ.image C, mass P₁ C c * Gm (prodW (condP P₁ C c) P₂) (X c) M s ≤
      Gm (prodW P₁ P₂) Z M s := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hP : ∀ q, 0 ≤ prodW P₁ P₂ q := prodW_nonneg hP1 hP2
  have hP1' : ∑ q, prodW P₁ P₂ q = 1 := by rw [sum_prodW, h1, h2, one_mul]
  have hMM : 1 ≤ M * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := gap_concave (C := fun q : Ω₁ × Ω₂ => C q.1) hP hP1' Z (by positivity : 0 < s / M) hMM
  have hsc : ((M * M : ℕ) : ℝ) * (s / M) = M * s := by push_cast; field_simp
  rw [hsc, image_fst_label C h2] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun c _ => ?_
  rw [mass_prodW_fst h2 C c]
  unfold Gm
  rw [avgEnt_cond_congr C h2 Z (X c) c (hX c), avgEnt_cond_congr C h2 Z (X c) c (hX c)]

end mixC

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

lemma abs_slp_le_one (w : List ι) : |S.slp w| ≤ 1 :=
  (S.abs_slp_le w).trans (pow_le_one₀ S.rmax_nonneg S.rmax_lt_one.le)

lemma avgEnt_append (n dp : ℕ) (s : ℝ) :
    avgEnt (prodW (iidP S.p n) (iidP S.p dp))
        (fun q => S.Tvar n q.1 + S.slp (List.ofFn q.1) * S.Tvar dp q.2) s =
      avgEnt (iidP S.p (n + dp)) (S.Tvar (n + dp)) s := by
  rw [← avgEnt_equiv (appendEquiv n dp ι) (iidP S.p (n + dp)) (S.Tvar (n + dp)) s,
    S.iidP_comp_append n dp]
  congr 1
  funext q
  simp only [Function.comp]
  exact (S.Tvar_append n dp q.1 q.2).symm

lemma Gm_append (n dp M : ℕ) (s : ℝ) :
    Gm (prodW (iidP S.p n) (iidP S.p dp))
        (fun q => S.Tvar n q.1 + S.slp (List.ofFn q.1) * S.Tvar dp q.2) M s =
      Gm (iidP S.p (n + dp)) (S.Tvar (n + dp)) M s := by
  unfold Gm; rw [S.avgEnt_append, S.avgEnt_append]

lemma scl_anti {ρ : ℝ} (hρ : 0 < ρ) {j J : ℕ} (h : j ≤ J) : scl ρ J ≤ scl ρ j := by
  unfold scl
  exact div_le_div_of_nonneg_left hρ.le (by positivity) (pow_le_pow_right₀ one_le_two h)

/-- **The telescoping inequality at depth `dp`.** -/
theorem tele_finite {δ : ℝ} (hδ : 0 < δ) (hdef : ∀ v > 0, δ ≤ S.gdef v)
    {b N k M : ℕ} (hk : 1 ≤ k) (hM : 16 * k < M) (hMδ : (16 * k + 1) * log 2 / M ≤ δ / 4)
    {ρ : ℝ} (hρ : 0 < ρ) {J : ℕ}
    (hJ : ∀ w w' : Fin (b * N) → ι, S.Tvar (b * N) w ≠ S.Tvar (b * N) w' →
      scl ρ J ≤ |S.Tvar (b * N) w - S.Tvar (b * N) w'|)
    {dp : ℕ} (hdp : ∀ w, scl ρ J / (16 * k) ≤ w →
      S.gdef w - δ / 4 ≤ bitD (iidP S.p dp) (S.Tvar dp) w w) :
    k * ((ent (iidP S.p (b * N)) (pr (blockC b N) (S.Tvar (b * N))) -
        ent (iidP S.p (b * N)) (blockC b N)) -
        (avgEnt (iidP S.p (b * N + dp)) (S.Tvar (b * N + dp)) ρ + log 2)) ≤
      (Fintype.card (Fin b → ι) * N : ℕ) * log (k + 1) +
        k * (3 + k * log 5) / (δ / 2) * ∑ j ∈ range J,
          (Gm (iidP S.p (b * N + dp)) (S.Tvar (b * N + dp)) M (scl ρ j) -
            ∑ w : Fin (b * N) → ι, iidP S.p (b * N) w *
              Gm (iidP S.p dp) (S.Tvar dp) M (scl ρ j / |S.slp (List.ofFn w)|)) := by
  classical
  set n := b * N
  set W := iidP S.p n
  have hW : ∀ w, 0 ≤ W w := iidP_nonneg S.p_nonneg n
  have hW1 : ∑ w, W w = 1 := iidP_sum S.p_sum n
  set Wd := iidP S.p dp
  have hWd : ∀ w, 0 ≤ Wd w := iidP_nonneg S.p_nonneg dp
  have hWd1 : ∑ w, Wd w = 1 := iidP_sum S.p_sum dp
  set C : (Fin n → ι) → List (ι → ℕ) := blockC b N
  set Tn := S.Tvar n
  set η := δ / 2
  have hη : 0 < η := by positivity
  set Ck := k * (3 + k * log 5) / η
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hCk : 0 ≤ Ck := by have := log_pos (by norm_num : (1:ℝ) < 5); positivity
  have hM1 : 1 ≤ M := by omega
  -- representatives and slopes
  set rep : List (ι → ℕ) → (Fin n → ι) := fun c =>
    if h : ∃ w, C w = c then Classical.choose h else fun _ => Classical.arbitrary ι
  set Rc : List (ι → ℕ) → ℝ := fun c => S.slp (List.ofFn (rep c))
  have hRc : ∀ w, S.slp (List.ofFn w) = Rc (C w) := by
    intro w
    have hex : ∃ w', C w' = C w := ⟨w, rfl⟩
    simp only [Rc, rep, dif_pos hex]
    exact S.slp_of_blockC b N (Classical.choose_spec hex).symm
  have hRc0 : ∀ c, Rc c ≠ 0 := fun c => S.slp_ne _
  have hRc1 : ∀ c, |Rc c| ≤ 1 := fun c => S.abs_slp_le_one _
  set U : List (ι → ℕ) → (Fin dp → ι) → ℝ := fun c w' => Rc c * S.Tvar dp w'
  set Tc : List (ι → ℕ) → Finset ℝ := fun c => Classical.choose (S.card_sums_le b k N c)
  have hTc : ∀ c, (Tc c).card ≤ (k + 1) ^ (Fintype.card (Fin b → ι) * N) ∧
      ∀ w : Fin k → (Fin n → ι), (∀ i, C (w i) = c) → ∑ i, Tn (w i) ∈ Tc c :=
    fun c => Classical.choose_spec (S.card_sums_le b k N c)
  set D : List (ι → ℕ) → ℕ → ℝ := fun c j =>
    Gm (prodW (condP W C c) Wd) (fun q => Tn q.1 + U c q.2) M (scl ρ j) - Gm Wd (U c) M (scl ρ j)
  set Z : (Fin n → ι) × (Fin dp → ι) → ℝ := fun q => Tn q.1 + S.slp (List.ofFn q.1) * S.Tvar dp q.2
  set X : List (ι → ℕ) → (Fin n → ι) × (Fin dp → ι) → ℝ := fun c q => Tn q.1 + U c q.2
  have hX : ∀ c q, C q.1 = c → X c q = Z q := by
    intro c q hc; simp only [X, Z, U]; rw [hRc q.1, hc]
  -- the inequality at each value of the counts
  have hper : ∀ c ∈ univ.image C, mass W C c * (k * (ent (condP W C c) Tn -
      ent (condP W C c) (fun w => ⌊Tn w / ρ⌋))) ≤
      mass W C c * (log (Tc c).card + Ck * ∑ j ∈ range J, D c j) := by
    intro c _
    rcases (mass_nonneg (X := C) hW c).lt_or_eq with hm | hm
    · refine mul_le_mul_of_nonneg_left ?_ hm.le
      have hQ : ∀ w, 0 ≤ condP W C c w := condP_nonneg hW c
      have hQ1 : ∑ w, condP W C c w = 1 := condP_sum c hm.ne'
      refine pair_ineq hQ hQ1 hρ hk J hJ (Tc c) (fun w hw => (hTc c).2 w fun i => ?_) hη
        (D c) fun j hj => ?_
      · have := hw i; unfold condP at this
        split_ifs at this with hci
        · exact hci
        · exact absurd this (lt_irrefl 0)
      · have hsj : 0 < scl ρ j := scl_pos hρ j
        refine pair_cost hQ hQ1 hWd hWd1 hM1 hsj hη.le
          (fun ω ω' h => (labS_width hρ j h.symm).le) fun v hv1 hv2 => ?_
        have hr0 : 0 < scl ρ j / (16 * k) := by positivity
        have hv0 : v ≠ 0 := fun h => by rw [h, abs_zero] at hv1; linarith
        have g := gain_finite (P := Wd) (U := U c) hWd hWd1 hsj hk hM hv1 hv2
        rw [show U c = fun w' => Rc c * S.Tvar dp w' from rfl, bitD_mul_self (hRc0 c) hv0] at g
        have hR0 : 0 < |Rc c| := abs_pos.mpr (hRc0 c)
        have hwv : |v| ≤ |v| / |Rc c| := le_div_self (abs_nonneg v) hR0 (hRc1 c)
        have hJj : scl ρ J / (16 * k) ≤ scl ρ j / (16 * k) :=
          div_le_div_of_nonneg_right (scl_anti hρ hj.le) (by positivity)
        have hw0 : scl ρ J / (16 * k) ≤ |v| / |Rc c| := hJj.trans (hv1.trans hwv)
        have h1 := hdp _ hw0
        have h2 := hdef (|v| / |Rc c|) (by positivity)
        show η ≤ _
        simp only [η]
        linarith
    · rw [← hm]; simp
  have hsum := sum_le_sum hper
  -- the left side
  have hA : ∑ c ∈ univ.image C, mass W C c * ent (condP W C c) Tn =
      ent W (pr C Tn) - ent W C := sum_mass_ent_condP hW Tn
  have hmass1 : ∑ c ∈ univ.image C, mass W C c = 1 := by rw [sum_mass, hW1]
  have hB : ∑ c ∈ univ.image C, mass W C c * ent (condP W C c) (fun w => ⌊Tn w / ρ⌋) ≤
      avgEnt (iidP S.p (n + dp)) (S.Tvar (n + dp)) ρ + log 2 := by
    have step : ∀ c ∈ univ.image C, mass W C c * ent (condP W C c) (fun w => ⌊Tn w / ρ⌋) ≤
        mass W C c * (avgEnt (prodW (condP W C c) Wd) (X c) ρ + log 2) := by
      intro c _
      rcases (mass_nonneg (X := C) hW c).lt_or_eq with hm | hm
      · refine mul_le_mul_of_nonneg_left ?_ hm.le
        have hQ : ∀ w, 0 ≤ condP W C c w := condP_nonneg hW c
        have hQ1 : ∑ w, condP W C c w = 1 := condP_sum c hm.ne'
        have e1 := ent_floor_le (X := Tn) hQ hQ1 hρ
        have e2 := avgEnt_conv_ge hQ hQ1 hWd hWd1 Tn (U c) hρ
        exact e1.trans (by linarith)
      · rw [← hm]; simp
    have hmix := avgEnt_mixC C hW hW1 hWd hWd1 Z X hX hρ
    rw [S.avgEnt_append] at hmix
    calc _ ≤ ∑ c ∈ univ.image C, mass W C c * (avgEnt (prodW (condP W C c) Wd) (X c) ρ + log 2) :=
          sum_le_sum step
      _ = ∑ c ∈ univ.image C, mass W C c * avgEnt (prodW (condP W C c) Wd) (X c) ρ + log 2 := by
          rw [sum_congr rfl (fun c _ => mul_add _ _ _), sum_add_distrib, ← sum_mul, hmass1,
            one_mul]
      _ ≤ _ := by linarith
  -- the right side
  have hC : ∑ c ∈ univ.image C, mass W C c * log (Tc c).card ≤
      (Fintype.card (Fin b → ι) * N : ℕ) * log (k + 1) := by
    have hl : ∀ c, log (Tc c).card ≤ (Fintype.card (Fin b → ι) * N : ℕ) * log (k + 1) := by
      intro c
      have hk1 : (0:ℝ) ≤ log (k + 1) := log_nonneg (by linarith)
      rcases Nat.eq_zero_or_pos (Tc c).card with h0 | hpos
      · rw [h0, Nat.cast_zero, log_zero]; positivity
      · have := (hTc c).1
        calc log (Tc c).card ≤ log (((k + 1) ^ (Fintype.card (Fin b → ι) * N) : ℕ) : ℝ) :=
              log_le_log (by exact_mod_cast hpos) (by exact_mod_cast this)
          _ = _ := by push_cast; rw [log_pow]; push_cast; ring
    calc _ ≤ ∑ c ∈ univ.image C, mass W C c *
          ((Fintype.card (Fin b → ι) * N : ℕ) * log (k + 1)) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hl c) (mass_nonneg hW c)
      _ = _ := by rw [← sum_mul, hmass1, one_mul]
  have hD : ∀ j, ∑ c ∈ univ.image C, mass W C c * D c j ≤
      Gm (iidP S.p (n + dp)) (S.Tvar (n + dp)) M (scl ρ j) -
        ∑ w : Fin n → ι, W w * Gm Wd (S.Tvar dp) M (scl ρ j / |S.slp (List.ofFn w)|) := by
    intro j
    have hsj : 0 < scl ρ j := scl_pos hρ j
    have hmix := Gm_mixC C hW hW1 hWd hWd1 Z X hX hM1 hsj
    rw [S.Gm_append] at hmix
    have hE : ∑ c ∈ univ.image C, mass W C c * Gm Wd (U c) M (scl ρ j) =
        ∑ w : Fin n → ι, W w * Gm Wd (S.Tvar dp) M (scl ρ j / |S.slp (List.ofFn w)|) := by
      have := sum_fiber W C (fun c => Gm Wd (S.Tvar dp) M (scl ρ j / |Rc c|))
      rw [show (∑ w : Fin n → ι, W w * Gm Wd (S.Tvar dp) M (scl ρ j / |S.slp (List.ofFn w)|)) =
        ∑ w, W w * Gm Wd (S.Tvar dp) M (scl ρ j / |Rc (C w)|) from
        sum_congr rfl fun w _ => by rw [hRc w], this]
      exact sum_congr rfl fun c _ => by rw [Gm_mul hM1 hsj (hRc0 c)]
    simp only [D, mul_sub, sum_sub_distrib]
    rw [hE]
    linarith
  -- combine
  have hL : ∑ c ∈ univ.image C, mass W C c * (k * (ent (condP W C c) Tn -
      ent (condP W C c) (fun w => ⌊Tn w / ρ⌋))) =
      k * (∑ c ∈ univ.image C, mass W C c * ent (condP W C c) Tn -
        ∑ c ∈ univ.image C, mass W C c * ent (condP W C c) (fun w => ⌊Tn w / ρ⌋)) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by ring
  have hR : ∑ c ∈ univ.image C, mass W C c * (log (Tc c).card + Ck * ∑ j ∈ range J, D c j) =
      ∑ c ∈ univ.image C, mass W C c * log (Tc c).card +
        Ck * ∑ j ∈ range J, ∑ c ∈ univ.image C, mass W C c * D c j := by
    calc _ = ∑ c ∈ univ.image C, (mass W C c * log (Tc c).card +
          Ck * ∑ j ∈ range J, mass W C c * D c j) :=
          sum_congr rfl fun c _ => by rw [mul_add, mul_left_comm, mul_sum]
      _ = ∑ c ∈ univ.image C, mass W C c * log (Tc c).card +
          Ck * ∑ c ∈ univ.image C, ∑ j ∈ range J, mass W C c * D c j := by
          rw [sum_add_distrib, ← mul_sum]
      _ = _ := by rw [sum_comm (s := univ.image C)]
  rw [hL, hR, hA] at hsum
  have hDs : Ck * ∑ j ∈ range J, ∑ c ∈ univ.image C, mass W C c * D c j ≤
      Ck * ∑ j ∈ range J, (Gm (iidP S.p (n + dp)) (S.Tvar (n + dp)) M (scl ρ j) -
        ∑ w : Fin n → ι, W w * Gm Wd (S.Tvar dp) M (scl ρ j / |S.slp (List.ofFn w)|)) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hD j) hCk
  nlinarith

end AffSys
end
end Okamoto.Info
