import Okamoto.TeleTools

/-! # Letter counts in blocks (Section 3, the telescoping sum)

Reveal the letter counts of the consecutive `b`-blocks of a word of length `bN`.
They fix the signed slope, carry at most `N m log(b+1)` nats, and the sums of `k`
heights with the same counts take at most `(k+1)^{N m^b}` values. The deficit
also holds at finite depth, uniformly on scales bounded below. -/

namespace Okamoto.Info
noncomputable section
open Real Finset Filter Topology

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

lemma slp_append (v w : List ι) : S.slp (v ++ w) = S.slp v * S.slp w := by
  induction v with
  | nil => simp [slp]
  | cons i v ih => simp only [List.cons_append, slp, ih]; ring

/-- The slope depends only on the letter counts. -/
lemma slp_eq_prod_count (w : List ι) : S.slp w = ∏ a, S.l a ^ w.count a := by
  induction w with
  | nil => simp [slp]
  | cons i w ih =>
    simp only [slp, ih, List.count_cons, beq_iff_eq, pow_add, prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [show (∏ a, S.l a ^ (if i = a then 1 else 0)) = ∏ a, (if a = i then S.l a else 1) from
      prod_congr rfl fun a _ => by by_cases h : i = a <;> simp [h, eq_comm]]
    rw [prod_ite_eq' univ i]; simp

/-- Letter counts of a block. -/
def cntW {b : ℕ} (v : Fin b → ι) : ι → ℕ := fun a => (List.ofFn v).count a

/-- Letter counts of the consecutive `b`-blocks. -/
def blockC (b : ℕ) : (N : ℕ) → (Fin (b * N) → ι) → List (ι → ℕ)
  | 0 => fun _ => []
  | N + 1 => fun w => blockC b N ((appendEquiv (b * N) b ι).symm w).1 ++
      [cntW ((appendEquiv (b * N) b ι).symm w).2]

omit [Nonempty ι] in
lemma blockC_append (b N : ℕ) (q : (Fin (b * N) → ι) × (Fin b → ι)) :
    blockC b (N + 1) (appendEquiv (b * N) b ι q) = blockC b N q.1 ++ [cntW q.2] := by
  simp only [blockC, Equiv.symm_apply_apply]

omit [Nonempty ι] in
lemma ofFn_append (n m : ℕ) (q : (Fin n → ι) × (Fin m → ι)) :
    List.ofFn (appendEquiv n m ι q) = List.ofFn q.1 ++ List.ofFn q.2 := by
  simp only [appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append]

/-- Equal block counts give equal slopes. -/
theorem slp_of_blockC (b N : ℕ) {w w' : Fin (b * N) → ι} (h : blockC b N w = blockC b N w') :
    S.slp (List.ofFn w) = S.slp (List.ofFn w') := by
  induction N with
  | zero =>
    have e1 : List.ofFn w = [] := List.eq_nil_of_length_eq_zero (by simp)
    have e2 : List.ofFn w' = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [e1, e2]
  | succ N ih =>
    obtain ⟨q, rfl⟩ := (appendEquiv (b * N) b ι).surjective w
    obtain ⟨q', rfl⟩ := (appendEquiv (b * N) b ι).surjective w'
    rw [blockC_append, blockC_append] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have h2' : cntW q.2 = cntW q'.2 := List.singleton_inj.mp h2
    rw [ofFn_append, ofFn_append, S.slp_append, S.slp_append, ih h1]
    congr 1
    rw [S.slp_eq_prod_count, S.slp_eq_prod_count]
    exact prod_congr rfl fun a _ => by
      rw [show (List.ofFn q.2).count a = (List.ofFn q'.2).count a from congrFun h2' a]

/-- The block counts carry at most `N m log(b+1)` nats. -/
theorem ent_blockC_le (b N : ℕ) :
    ent (iidP S.p (b * N)) (blockC b N) ≤ N * (Fintype.card ι * log (b + 1)) := by
  induction N with
  | zero =>
    rw [ent_eq_zero_of_const (iidP_sum S.p_sum _) (fun x y => rfl)]; simp
  | succ N ih =>
    have e1 := ent_iid_append (p := S.p) (b * N) b (blockC b (N + 1))
    have e2 : ent (prodW (iidP S.p (b * N)) (iidP S.p b))
        (fun q => blockC b (N + 1) (appendEquiv (b * N) b ι q)) =
        ent (prodW (iidP S.p (b * N)) (iidP S.p b)) (fun q => (blockC b N q.1, cntW q.2)) :=
      ent_congr fun x y => by
        rw [blockC_append, blockC_append, Prod.mk.injEq]
        constructor
        · intro h; obtain ⟨h1, h2⟩ := List.append_inj' h rfl
          exact ⟨h1, List.singleton_inj.mp h2⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]
    have e3 := ent_prodW_pair (iidP_nonneg S.p_nonneg (b * N)) (iidP_nonneg S.p_nonneg b)
      (iidP_sum S.p_sum (b * N)) (iidP_sum S.p_sum b) (X := blockC b N) (Y := cntW)
    have hc : ent (iidP S.p b) cntW ≤ Fintype.card ι * log (b + 1) := by
      have := ent_le_log_card (iidP_nonneg S.p_nonneg b) (iidP_sum S.p_sum b) (X := cntW)
        (Fintype.piFinset fun _ : ι => range (b + 1)) (fun v _ => by
          rw [Fintype.mem_piFinset]; intro a
          rw [mem_range, Nat.lt_succ_iff]
          exact (List.count_le_length).trans (by simp))
      refine this.trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ]
      push_cast; rw [log_pow]
    have hb : b * (N + 1) = b * N + b := rfl
    rw [show ent (iidP S.p (b * (N + 1))) (blockC b (N + 1)) =
      ent (iidP S.p (b * N + b)) (blockC b (N + 1)) from rfl, e1, e2, e3]
    push_cast
    linarith

/-- Sums of `k` heights with given block counts take at most `(k+1)^{N m^b}` values. -/
theorem card_sums_le (b k : ℕ) (N : ℕ) (c : List (ι → ℕ)) :
    ∃ T : Finset ℝ, T.card ≤ (k + 1) ^ (Fintype.card (Fin b → ι) * N) ∧
      ∀ w : Fin k → (Fin (b * N) → ι), (∀ i, blockC b N (w i) = c) →
        ∑ i, S.Tvar (b * N) (w i) ∈ T := by
  induction N generalizing c with
  | zero =>
    refine ⟨{0}, by simp, fun w _ => ?_⟩
    have : ∀ i, S.Tvar (b * 0) (w i) = 0 := fun i => by
      have e : List.ofFn (w i) = [] := List.eq_nil_of_length_eq_zero (by simp)
      simp only [Tvar, e, trn]
    rw [mem_singleton]; exact sum_eq_zero fun i _ => this i
  | succ N ih =>
    obtain ⟨T1, hT1c, hT1⟩ := ih c.dropLast
    classical
    set R : ℝ := if h : ∃ w1 : Fin (b * N) → ι, blockC b N w1 = c.dropLast then
      S.slp (List.ofFn (Classical.choose h)) else 0
    set B : Finset ℝ := univ.image fun μ : (Fin b → ι) → Fin (k + 1) =>
      ∑ u, (μ u : ℝ) * S.Tvar b u
    refine ⟨(T1 ×ˢ B).image fun x => x.1 + R * x.2, ?_, fun w hw => ?_⟩
    · calc ((T1 ×ˢ B).image fun x => x.1 + R * x.2).card ≤ (T1 ×ˢ B).card := card_image_le
        _ = T1.card * B.card := card_product _ _
        _ ≤ (k + 1) ^ (Fintype.card (Fin b → ι) * N) * (k + 1) ^ Fintype.card (Fin b → ι) := by
            refine Nat.mul_le_mul hT1c ?_
            refine card_image_le.trans ?_
            simp [Fintype.card_fun]
        _ = (k + 1) ^ (Fintype.card (Fin b → ι) * (N + 1)) := by rw [← pow_add]; ring_nf
    · set q := fun i => (appendEquiv (b * N) b ι).symm (w i)
      have hwq : ∀ i, w i = appendEquiv (b * N) b ι (q i) := fun i => by simp [q]
      have hc1 : ∀ i, blockC b N (q i).1 = c.dropLast := fun i => by
        have := hw i
        rw [hwq i, blockC_append] at this
        rw [← this, List.dropLast_concat]
      have hR : ∀ i, S.slp (List.ofFn (q i).1) = R := fun i => by
        have hex : ∃ w1 : Fin (b * N) → ι, blockC b N w1 = c.dropLast := ⟨_, hc1 i⟩
        simp only [R, dif_pos hex]
        exact S.slp_of_blockC b N ((hc1 i).trans (Classical.choose_spec hex).symm)
      have hsum : ∑ i, S.Tvar (b * (N + 1)) (w i) =
          ∑ i, S.Tvar (b * N) (q i).1 + R * ∑ i, S.Tvar b (q i).2 := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [hwq i]
        have := S.Tvar_append (b * N) b (q i).1 (q i).2
        rw [hR i] at this
        exact this
      rw [hsum]
      refine mem_image.mpr ⟨(∑ i, S.Tvar (b * N) (q i).1, ∑ i, S.Tvar b (q i).2),
        mem_product.mpr ⟨hT1 _ hc1, ?_⟩, rfl⟩
      refine mem_image.mpr ⟨fun u => ⟨(univ.filter fun i => (q i).2 = u).card, ?_⟩,
        mem_univ _, ?_⟩
      · exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))
      · simp only
        rw [show (∑ i, S.Tvar b (q i).2) = ∑ i, ∑ u, (if (q i).2 = u then S.Tvar b u else 0) from
          sum_congr rfl fun i _ => by rw [sum_ite_eq]; simp, sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The deficit at finite depth, uniformly on scales `≥ w₀`. -/
theorem deficit_finite {w₀ ε : ℝ} (hw₀ : 0 < w₀) (hε : 0 < ε) :
    ∀ᶠ dp : ℕ in atTop, ∀ w, w₀ ≤ w →
      S.gdef w - ε ≤ bitD (iidP S.p dp) (S.Tvar dp) w w := by
  have h1 := S.eventually_rmax_small hw₀
  have h2 := (S.tendsto_rmax_pow_div hw₀).eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 2))
  filter_upwards [h1, h2] with dp hdp hh w hw
  have hw0 : 0 < w := hw₀.trans_le hw
  rw [bitD_self (iidP_nonneg S.p_nonneg dp) (iidP_sum S.p_sum dp) hw0, gdef]
  have c1 := S.HT_close hw0 (hdp.trans (by linarith))
  have c2 := S.HT_close (by positivity : 0 < 2 * w) (hdp.trans (by linarith))
  have hx0 : 0 ≤ S.rmax ^ dp := pow_nonneg S.rmax_nonneg dp
  have hy : S.rmax ^ dp / w₀ ≤ 2 / 3 := by rw [div_le_iff₀ hw₀]; linarith
  have m1 : h3 (S.rmax ^ dp / w) ≤ h3 (S.rmax ^ dp / w₀) :=
    h3_mono (by positivity) (div_le_div_of_nonneg_left hx0 hw₀ hw) hy
  have m2 : h3 (S.rmax ^ dp / (2 * w)) ≤ h3 (S.rmax ^ dp / w₀) :=
    h3_mono (by positivity) (div_le_div_of_nonneg_left hx0 hw₀ (by linarith)) hy
  rw [abs_le] at c1 c2
  linarith [c1.1, c1.2, c2.1, c2.2]

end AffSys
end
end Okamoto.Info
