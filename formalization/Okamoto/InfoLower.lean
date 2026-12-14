import Okamoto.InfoGrid

/-! # Lemma 5, the lower bound from finite grids

For a law `P` on words of length `N` with `Y < X`,
`dim_H G_a ≥ H/X + (1/Y - 1/X) I_*`, where `I_*` is the first-block information of
the block system. Take `m` independent blocks, condition on the total middle-digit
count, apply the Gibbs inequality on the typical types and use the grid bound. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

lemma contribution_le_D {a : ℝ} {n k : ℕ} (hk : k ≤ n) : contribution a n k ≤ D a n :=
  le_max_of_le_right (Finset.le_sup' (contribution a n) (mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma ent_congr_support {Ω α : Type*} [Fintype Ω] [DecidableEq α] {P : Ω → ℝ} {X X' : Ω → α}
    (h : ∀ q, P q ≠ 0 → X q = X' q) : ent P X = ent P X' := by
  have := ent_comp_eq (P := P) (P' := P) (X := X) (X' := X') (mass_congr_support h) id
  simpa using this

variable {a : ℝ} {N : ℕ} (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) [Nonempty (BAlph P)]

include ha12 ha1 hN hP h1

lemma ent_blockSys_id : ent (blockSys ha12 ha1 hN P hP h1).p id = ent P id := by
  rw [ent_id_eq, ent_id_eq]
  simp only [blockSys]
  rw [Finset.sum_coe_sort (bsupp P) (fun ω => negMulLog (P ω))]
  refine sum_subset (subset_univ _) fun ω _ h => ?_
  have : P ω = 0 := le_antisymm (not_lt.mp fun h' => h (mem_bsupp.mpr h')) (hP ω)
  rw [this, negMulLog_zero]

lemma Y_bK {m : ℕ} (v : Fin m → BAlph P) :
    Y a (m * N) (bK v) = ∑ t, log (1 / |(blockSys ha12 ha1 hN P hP h1).l (v t)|) := by
  rw [← AffSys.log_inv_slp, abs_slp_bword ha12 ha1 hN hP h1, Y, one_div, log_inv]

/-- **The finite inequality.** -/
theorem info_lower_finite {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (hY : (blockSys ha12 ha1 hN P hP h1).chi + δ < X N) :
    ent P id / X N + (1 / ((blockSys ha12 ha1 hN P hP h1).chi + δ) - 1 / X N) *
        ((blockSys ha12 ha1 hN P hP h1).HT (exp (-(m * (blockSys ha12 ha1 hN P hP h1).chi))) / m) -
      (log (m * N + 1) / (m * X N) +
        (1 / ((blockSys ha12 ha1 hN P hP h1).chi + δ) - 1 / X N) *
          ((log 4 + sqrt (m * (blockSys ha12 ha1 hN P hP h1).sig2) + log (m * N + 1)) / m) +
        X N / ((blockSys ha12 ha1 hN P hP h1).chi + δ) *
          ((blockSys ha12 ha1 hN P hP h1).sig2 / (m * δ ^ 2))) ≤ D a (m * N) := by
  classical
  set S := blockSys ha12 ha1 hN P hP h1
  set χ := S.chi
  set σ2 := S.sig2
  set W := iidP S.p m
  have hW : ∀ v, 0 ≤ W v := iidP_nonneg S.p_nonneg m
  have hW1 : ∑ v, W v = 1 := iidP_sum S.p_sum m
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hχ := S.chi_pos
  have hXN : 0 < X N := X_pos (by omega)
  have hXm : X (m * N) = m * X N := by unfold X; push_cast; ring
  have hmN : 0 < m * N := Nat.mul_pos (by omega) (by omega)
  set K := fun v : Fin m → BAlph P => bK v
  set J := fun v : Fin m → BAlph P => bJ a v
  set wd := fun v : Fin m → BAlph P => bword v
  set ρm := exp (-(m * χ))
  set K0 := 1 / (χ + δ) - 1 / X N
  have hK0 : 0 ≤ K0 := by rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) hY.le
  set c := K0 / m
  have hc0 : 0 ≤ c := div_nonneg hK0 hm0.le
  set B0 := X N / (χ + δ)
  -- the grid bound
  have hgrid := HT_le_rows ha12 ha1 hN hP h1 (exp_pos (-(m * χ))) m
  have hlogt : ∑ v : Fin m → BAlph P, W v * log (2 * height a (m * N) (bK v) / ρm + 2) ≤
      log 4 + sqrt (m * σ2) := by
    have hdev := iid_abs_dev S.p_nonneg S.p_sum (fun i => log (1 / |S.l i|) - χ)
      (by simp only [mul_sub, sum_sub_distrib, ← sum_mul, S.p_sum, one_mul]
          exact sub_eq_zero.mpr rfl) m
    have hpt : ∀ v : Fin m → BAlph P, log (2 * height a (m * N) (bK v) / ρm + 2) ≤
        log 4 + |∑ t, (log (1 / |S.l (v t)|) - χ)| := by
      intro v
      set x := ∑ t, (log (1 / |S.l (v t)|) - χ)
      have hx : ∑ t, log (1 / |S.l (v t)|) = x + m * χ := by
        simp only [x, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hh : height a (m * N) (bK v) = exp (-(x + m * χ)) := by
        rw [← hx, ← Y_bK ha12 ha1 hN hP h1, Y, neg_neg, exp_log (height_pos ha12 _ _)]
      have e1 : 2 * height a (m * N) (bK v) / ρm = 2 * exp (-x) := by
        rw [hh]; simp only [ρm]; rw [mul_div_assoc, ← exp_sub]; congr 2; ring
      rw [e1]
      have h4 : 2 * exp (-x) + 2 ≤ 4 * exp |x| := by
        have := exp_le_exp.mpr (neg_le_abs x)
        have := one_le_exp (abs_nonneg x)
        linarith
      calc log (2 * exp (-x) + 2) ≤ log (4 * exp |x|) := log_le_log (by positivity) h4
        _ = log 4 + |x| := by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    calc _ ≤ ∑ v : Fin m → BAlph P, W v * (log 4 + |∑ t, (log (1 / |S.l (v t)|) - χ)|) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) (hW v)
      _ = log 4 + ∑ v : Fin m → BAlph P, W v * |∑ t, (log (1 / |S.l (v t)|) - χ)| := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hW1, one_mul]
      _ ≤ log 4 + sqrt (m * σ2) := by
          have : ∑ i, S.p i * (log (1 / |S.l i|) - χ) ^ 2 = σ2 := rfl
          rw [this] at hdev; linarith
  -- entropy of the count
  have hKent : ent W K ≤ log (m * N + 1) := by
    have := ent_le_log_card hW hW1 (range (m * N + 1)) (X := K) fun v _ => by
      rw [mem_range, Nat.lt_succ_iff]
      have := mid_le (bword v); rw [bword, length_bflat, List.length_ofFn] at this; exact this
    rw [card_range] at this; push_cast at this; exact this
  -- entropy of the words
  have hwd_ent : ent W wd = m * ent P id := by
    have e1 : ent W wd = ent W id := by
      have := ent_comp_injective (P := W) (X := id) (f := fun v : Fin m → BAlph P => bword v)
        bflat_injective
      exact this
    have e2 : ent W (id : (Fin m → BAlph P) → (Fin m → BAlph P)) = m * ent S.p id := by
      have := ent_iid_map S.p_nonneg S.p_sum (id : BAlph P → BAlph P) m
      exact this
    rw [e1, e2, ent_blockSys_id]
  have hKwd : ent W (pr K wd) = ent W wd := ent_congr fun v v' => by
    simp only [pr, Prod.mk.injEq, K, wd, bK]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by rw [h], h⟩
  have hsw := sum_mass_ent_condP (C := K) hW wd
  have hsJ := sum_mass_ent_condP (C := K) hW J
  -- bounds for each count value
  set typ : ℕ → Prop := fun k => Y a (m * N) k ≤ m * (χ + δ)
  set br : ℕ → ℝ := fun k => ent (condP W K k) wd / X (m * N) + c * ent (condP W K k) J
  have hbr_typ : ∀ k ∈ univ.image K, typ k → mass W K k * br k ≤ mass W K k * D a (m * N) := by
    intro k hk htyp
    rcases (mass_nonneg (X := K) hW k).lt_or_eq with hmk | hmk
    · refine mul_le_mul_of_nonneg_left ?_ hmk.le
      have hQ : ∀ v, 0 ≤ condP W K k v := condP_nonneg hW k
      have hQ1 : ∑ v, condP W K k v = 1 := condP_sum k hmk.ne'
      have hsupp : ∀ v, condP W K k v ≠ 0 → K v = k := fun v h => by
        unfold condP at h; split_ifs at h with hc
        · exact hc
        · exact absurd rfl h
      have hYk : Y a (m * N) k < X (m * N) := by
        rw [hXm]; simp only [typ] at htyp; nlinarith
      have hkn : k ≤ m * N := by
        obtain ⟨v, -, rfl⟩ := mem_image.mp hk
        have := mid_le (bword v); rw [bword, length_bflat, List.length_ofFn] at this; exact this
      have hg := gibbs_rows ha12 ha1 hmN hYk hQ hQ1 wd fun v hv => by
        have := bword_mem (N := N) v
        have h' : bK v = k := hsupp v hv.ne'
        rw [h'] at this; exact this
      have hJeq : ent (condP W K k) (fun v => row a (m * N) k (wd v)) = ent (condP W K k) J :=
        ent_congr_support fun v hv => by simp only [J, bJ, wd, ← hsupp v hv]; rfl
      rw [hJeq] at hg
      have hYkp : 0 < Y a (m * N) k := Y_pos ha12 ha1 hmN hkn
      have hcle : c ≤ 1 / Y a (m * N) k - 1 / X (m * N) := by
        simp only [c, K0, hXm]
        have : 1 / (m * (χ + δ)) ≤ 1 / Y a (m * N) k := one_div_le_one_div_of_le hYkp htyp
        rw [sub_div, div_div, div_div, mul_comm (χ + δ), mul_comm (X N)]
        linarith
      have hJ0 : 0 ≤ ent (condP W K k) J := ent_nonneg hQ hQ1
      have hcon : log (pressure a (m * N) k) / Y a (m * N) k ≤ D a (m * N) := by
        have := contribution_le_D (a := a) hkn
        rwa [contribution, if_pos hYk] at this
      simp only [br]
      nlinarith
    · rw [← hmk]; simp
  have hbr_atyp : ∀ k ∈ univ.image K, mass W K k * br k ≤ mass W K k * B0 := by
    intro k hk
    rcases (mass_nonneg (X := K) hW k).lt_or_eq with hmk | hmk
    · refine mul_le_mul_of_nonneg_left ?_ hmk.le
      have hQ : ∀ v, 0 ≤ condP W K k v := condP_nonneg hW k
      have hQ1 : ∑ v, condP W K k v = 1 := condP_sum k hmk.ne'
      have hw : ent (condP W K k) wd ≤ X (m * N) := by
        have := ent_le_log_card hQ hQ1 (words (m * N)) (X := wd) fun v _ => by
          rw [mem_words]; show (bflat (List.ofFn v)).length = m * N
          rw [length_bflat, List.length_ofFn]
        rw [card_words, Nat.cast_pow, log_pow] at this
        unfold X; push_cast at this ⊢; linarith
      have hJw : ent (condP W K k) J ≤ ent (condP W K k) wd := by
        have := ent_comp_le (P := condP W K k) (X := wd) hQ (fun w => row a (m * N) (mid w) w)
        exact this
      have hX0 : 0 < X (m * N) := by rw [hXm]; positivity
      have hw0 : 0 ≤ ent (condP W K k) wd := ent_nonneg hQ hQ1
      simp only [br]
      calc ent (condP W K k) wd / X (m * N) + c * ent (condP W K k) J
          ≤ X (m * N) / X (m * N) + c * X (m * N) := by
            gcongr
            exact hJw.trans hw
        _ = B0 := by
            rw [div_self hX0.ne', hXm]; simp only [c, K0, B0]
            field_simp; ring
    · rw [← hmk]; simp
  -- the atypical mass
  have hatyp : ∑ k ∈ (univ.image K).filter (fun k => ¬ typ k), mass W K k ≤ σ2 / (m * δ ^ 2) := by
    have hcheb := iid_chebyshev S.p_nonneg S.p_sum (fun i => log (1 / |S.l i|)) m
      (by positivity : 0 < m * δ)
    have e1 : ∑ k ∈ (univ.image K).filter (fun k => ¬ typ k), mass W K k =
        ∑ v, W v * (if ¬ typ (K v) then 1 else 0) := by
      rw [sum_filter]
      have := sum_fiber W K (fun k => if ¬ typ k then (1:ℝ) else 0)
      rw [this]
      exact sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [e1]
    refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hW v)) (hcheb.trans_eq ?_)
    · by_cases ht : typ (K v)
      · rw [if_neg (not_not.mpr ht)]; split_ifs <;> norm_num
      · rw [if_pos ht, if_pos]
        simp only [typ, not_le] at ht
        have hY' := Y_bK ha12 ha1 hN hP h1 v
        have : ∑ i, S.p i * log (1 / |S.l i|) = χ := rfl
        rw [this]
        have hKv : Y a (m * N) (K v) = Y a (m * N) (bK v) := rfl
        rw [hKv, hY'] at ht
        linarith
    · have : ∑ i, S.p i * (log (1 / |S.l i|) - ∑ i', S.p i' * log (1 / |S.l i'|)) ^ 2 = σ2 := rfl
      rw [this]; field_simp
  -- combine
  have hD0 : 0 ≤ D a (m * N) := le_trans zero_le_one (one_le_D a _)
  have hmass1 : ∑ k ∈ univ.image K, mass W K k = 1 := by rw [sum_mass, hW1]
  have hsplit := sum_filter_add_sum_filter_not (univ.image K) typ (fun k => mass W K k * br k)
  have hT : ∑ k ∈ (univ.image K).filter typ, mass W K k * br k ≤ D a (m * N) := by
    calc _ ≤ ∑ k ∈ (univ.image K).filter typ, mass W K k * D a (m * N) :=
          sum_le_sum fun k hk => hbr_typ k (mem_filter.mp hk).1 (mem_filter.mp hk).2
      _ = (∑ k ∈ (univ.image K).filter typ, mass W K k) * D a (m * N) := by rw [sum_mul]
      _ ≤ 1 * D a (m * N) := by
          gcongr
          rw [← hmass1]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun k _ _ => mass_nonneg hW k
      _ = D a (m * N) := one_mul _
  have hA : ∑ k ∈ (univ.image K).filter (fun k => ¬ typ k), mass W K k * br k ≤
      B0 * (σ2 / (m * δ ^ 2)) := by
    calc _ ≤ ∑ k ∈ (univ.image K).filter (fun k => ¬ typ k), mass W K k * B0 :=
          sum_le_sum fun k hk => hbr_atyp k (mem_filter.mp hk).1
      _ = B0 * ∑ k ∈ (univ.image K).filter (fun k => ¬ typ k), mass W K k := by
          rw [← sum_mul, mul_comm]
      _ ≤ B0 * (σ2 / (m * δ ^ 2)) := by
          have : 0 ≤ B0 := div_nonneg hXN.le (by linarith)
          gcongr
  have hall : ∑ k ∈ univ.image K, mass W K k * br k =
      (ent W wd - ent W K) / X (m * N) + c * (ent W (pr K J) - ent W K) := by
    simp only [br, mul_add, sum_add_distrib]
    rw [← hsJ, ← hKwd, ← hsw, sum_div, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun k _ => by ring
  have hJK : ent W (pr K J) ≥ S.HT ρm - log 4 - sqrt (m * σ2) := by linarith [hgrid, hlogt]
  rw [hwd_ent, hXm] at hall
  have hc_mul : c * (ent W (pr K J) - ent W K) ≥
      c * (S.HT ρm - log 4 - sqrt (m * σ2) - log (m * N + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  have hfirst : (m * ent P id - ent W K) / (m * X N) ≥ ent P id / X N - log (m * N + 1) / (m * X N) := by
    rw [ge_iff_le, sub_div, mul_div_mul_left _ _ hm0.ne']
    gcongr
  have hcexp : c * (S.HT ρm - log 4 - sqrt (m * σ2) - log (m * N + 1)) =
      K0 * (S.HT ρm / m) - K0 * ((log 4 + sqrt (m * σ2) + log (m * N + 1)) / m) := by
    simp only [c]; field_simp; ring
  linarith

end
end Okamoto
