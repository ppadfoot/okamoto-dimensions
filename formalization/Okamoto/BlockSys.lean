import Okamoto.RateMain
import Okamoto.ExactMap
import Okamoto.Limit
import Okamoto.Continuity

/-! # Blocks of the Okamoto system (Section 4)

A law `P` on the words of length `N` gives an affine system whose letters are the
positive-probability blocks, with the vertical maps `V_W`. Words made of `m` blocks
are Okamoto words of length `mN`. On the words with `k` middle digits, the
elementary Gibbs inequality bounds `H(W)/X + (1/Y - 1/X) H(J)` by the row term
`log Σ_j M_j^{Y/X} / Y` of the finite formula, for any law. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

variable {a : ℝ} {N : ℕ}

lemma abs_sl (ha12 : 1/2 < a) (w : Block) : |sl a w| = scale a w := by
  induction w with
  | nil => simp [sl, scale]
  | cons i w ih => rw [sl, scale, abs_mul, ih]

/-- The positive-probability blocks. -/
def bsupp (P : (Fin N → Digit) → ℝ) : Finset (Fin N → Digit) :=
  @Finset.filter _ (fun ω => 0 < P ω) (Classical.decPred _) univ

lemma mem_bsupp {P : (Fin N → Digit) → ℝ} {ω : Fin N → Digit} : ω ∈ bsupp P ↔ 0 < P ω := by
  unfold bsupp; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- Positive-probability blocks as a type. -/
abbrev BAlph (P : (Fin N → Digit) → ℝ) := ↥(bsupp P)

lemma pos_BAlph {P : (Fin N → Digit) → ℝ} (ω : BAlph P) : 0 < P ω.1 := mem_bsupp.mp ω.2

lemma sum_BAlph {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : (Fin N → Digit) → ℝ) :
    ∑ ω : BAlph P, P ω.1 * f ω.1 = ∑ ω, P ω * f ω := by
  rw [Finset.sum_coe_sort (bsupp P) (fun ω => P ω * f ω)]
  refine sum_subset (subset_univ _) fun ω _ h => ?_
  have : P ω = 0 := le_antisymm (not_lt.mp fun h' => h (mem_bsupp.mpr h')) (hP ω)
  rw [this, zero_mul]

lemma nonempty_BAlph {P : (Fin N → Digit) → ℝ} (h1 : ∑ ω, P ω = 1) : Nonempty (BAlph P) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : ∀ ω, ¬ 0 < P ω := fun ω hω => h.false ⟨ω, mem_bsupp.mpr hω⟩
  have hle : ∑ ω, P ω ≤ 0 := sum_nonpos fun ω _ => not_lt.mp (this ω)
  linarith

/-- The block system of a law on words of length `N`. -/
def blockSys (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N) (P : (Fin N → Digit) → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) : AffSys (BAlph P) where
  u ω := V a (List.ofFn ω.1) 0
  l ω := sl a (List.ofFn ω.1)
  p ω := P ω.1
  l_ne ω := sl_ne (by linarith) (by intro h; linarith) _
  l_lt ω := by
    rw [abs_sl ha12]
    refine (scale_le ha12 ha1 _).trans_lt ?_
    rw [List.length_ofFn]
    exact pow_lt_one₀ (by linarith) ha1 (by omega)
  maps ω x hx := by rw [← V_affine]; exact V_mem (by linarith) ha1 _ hx
  p_pos ω := pos_BAlph ω
  p_sum := by
    have := sum_BAlph hP (fun _ => 1)
    simp only [mul_one] at this
    rw [this, h1]

/-- The Okamoto word made of a list of blocks. -/
def bflat {P : (Fin N → Digit) → ℝ} (L : List (BAlph P)) : Block :=
  (L.map fun ω => List.ofFn ω.1).flatten

lemma bflat_cons {P : (Fin N → Digit) → ℝ} (ω : BAlph P) (L : List (BAlph P)) :
    bflat (ω :: L) = List.ofFn ω.1 ++ bflat L := by
  simp [bflat]

lemma length_bflat {P : (Fin N → Digit) → ℝ} (L : List (BAlph P)) :
    (bflat L).length = L.length * N := by
  induction L with
  | nil => simp [bflat]
  | cons ω L ih => rw [bflat_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; ring

variable (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)

lemma trn_blockSys (L : List (BAlph P)) :
    (blockSys ha12 ha1 hN P hP h1).trn L = V a (bflat L) 0 := by
  induction L with
  | nil => simp [AffSys.trn, bflat, V]
  | cons ω L ih =>
    rw [AffSys.trn, ih, bflat_cons, V_append]
    simp only [blockSys]
    rw [← V_affine]

lemma slp_blockSys (L : List (BAlph P)) :
    (blockSys ha12 ha1 hN P hP h1).slp L = sl a (bflat L) := by
  induction L with
  | nil => simp [AffSys.slp, bflat, sl]
  | cons ω L ih =>
    rw [AffSys.slp, ih, bflat_cons, sl_append]
    rfl

omit ha12 ha1 hN hP h1 in
lemma bflat_injective {m : ℕ} : Function.Injective fun v : Fin m → BAlph P => bflat (List.ofFn v) := by
  intro v v' h
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [List.ofFn_succ, bflat_cons] at h
    obtain ⟨h0, h1⟩ := List.append_inj h (by simp)
    have e0 : v 0 = v' 0 := Subtype.ext (List.ofFn_injective h0)
    have e1 := ih (v := fun i => v i.succ) (v' := fun i => v' i.succ) h1
    funext i
    refine Fin.cases e0 (fun j => ?_) i
    exact congrFun e1 j

/-- The chi of the block system is the mean negative log contraction. -/
lemma chi_blockSys : (blockSys ha12 ha1 hN P hP h1).chi =
    ∑ ω, P ω * log (1 / scale a (List.ofFn ω)) := by
  unfold AffSys.chi
  simp only [blockSys, abs_sl ha12]
  exact sum_BAlph hP (fun ω => log (1 / scale a (List.ofFn ω)))

include ha12 ha1 in
/-- **Gibbs inequality on a type**: for any law on words with `k` middle digits,
`H(W)/X + (1/Y - 1/X) H(J) ≤ log Σ_j M_j^{Y/X} / Y`. -/
theorem gibbs_rows {n k : ℕ} (hn : 0 < n) (hY : Y a n k < X n) {Ω : Type*} [Fintype Ω]
    {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1) (wd : Ω → Block)
    (hwd : ∀ ω, 0 < Q ω → wd ω ∈ W n k) :
    ent Q wd / X n + (1 / Y a n k - 1 / X n) * ent Q (fun ω => row a n k (wd ω)) ≤
      log (pressure a n k) / Y a n k := by
  classical
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < Q ω := by
    by_contra h; push Not at h
    have : ∑ ω, Q ω ≤ 0 := sum_nonpos fun ω _ => h ω
    linarith
  have hk : k ≤ n := by
    have := mem_W.mp (hwd ω₀ hω₀); rw [← this.2, ← this.1]; exact mid_le _
  have hYp : 0 < Y a n k := Y_pos ha12 ha1 hn hk
  have hX : 0 < X n := X_pos hn
  set R := fun ω => row a n k (wd ω)
  set θ := Y a n k / X n
  have hθ0 : 0 < θ := div_pos hYp hX
  have hrow : ∀ ω, 0 < Q ω → R ω ∈ rows a n k := fun ω h =>
    mem_image_of_mem _ (hwd ω h)
  have hMpos : ∀ ω, 0 < Q ω → 1 ≤ M a n k (R ω) := fun ω h => M_pos (hrow ω h)
  -- conditional entropy within a row
  have h1' := ent_pr_le_add_sum_log (X := wd) (Y := R) hQ hQ1 (fun j => max 1 (M a n k j))
    (fun j => by positivity) (fun j => fiber a n k j)
    (fun j => le_max_right _ _) (fun ω h => mem_fiber.mpr ⟨hwd ω h, rfl⟩)
  have h0 := ent_le_pr (X := wd) (Y := R) hQ
  have hlogM : ∀ ω, Q ω * log ((max 1 (M a n k (R ω)) : ℕ) : ℝ) =
      Q ω * log (M a n k (R ω)) := by
    intro ω
    rcases (hQ ω).lt_or_eq with h | h
    · rw [max_eq_right (hMpos ω h)]
    · rw [← h]; simp
  simp only [hlogM] at h1'
  -- the Gibbs inequality for the row index
  set Z := pressure a n k
  have hZ : 0 < Z := by
    unfold Z pressure
    refine sum_pos (fun j hj => ?_) ⟨R ω₀, hrow ω₀ hω₀⟩
    have := M_pos hj
    positivity
  set q : ℕ → ℝ := fun j => if j ∈ rows a n k then (M a n k j : ℝ) ^ θ / Z else 0
  have hq := ent_le_cross (X := R) hQ hQ1 q
    (fun ω h => by
      simp only [q, if_pos (hrow ω h)]
      have := M_pos (hrow ω h)
      positivity)
    (by
      calc ∑ j ∈ (univ.filter fun ω => 0 < Q ω).image R, q j ≤ ∑ j ∈ rows a n k, q j := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ?_
            · intro j hj
              obtain ⟨ω, hω, rfl⟩ := mem_image.mp hj
              exact hrow ω (mem_filter.mp hω).2
            · simp only [q]; split_ifs <;> positivity
        _ = 1 := by
            simp only [q]
            rw [sum_ite_of_true (fun j hj => hj), ← sum_div]
            exact div_self hZ.ne')
  have hlogq : ∀ ω, Q ω * -log (q (R ω)) = Q ω * (log Z - θ * log (M a n k (R ω))) := by
    intro ω
    rcases (hQ ω).lt_or_eq with h | h
    · have hm : (0:ℝ) < M a n k (R ω) := by exact_mod_cast M_pos (hrow ω h)
      simp only [q, if_pos (hrow ω h)]
      rw [log_div (by positivity) hZ.ne', log_rpow hm]; ring
    · rw [← h]; simp
  simp only [hlogq] at hq
  set E := ∑ ω, Q ω * log (M a n k (R ω))
  have hq' : ent Q R ≤ log Z - θ * E := by
    have : ∑ ω, Q ω * (log Z - θ * log (M a n k (R ω))) = log Z - θ * E := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hQ1, one_mul, E, mul_sum]
      congr 1; exact sum_congr rfl fun ω _ => by ring
    linarith
  have hEnt : ent Q wd ≤ ent Q R + E := le_trans h0 h1'
  have hc : 0 ≤ 1 / Y a n k - 1 / X n := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hYp hY.le
  have hR0 : 0 ≤ ent Q R := ent_nonneg hQ hQ1
  calc ent Q wd / X n + (1 / Y a n k - 1 / X n) * ent Q R
      ≤ (ent Q R + E) / X n + (1 / Y a n k - 1 / X n) * ent Q R := by
        gcongr
    _ = (ent Q R + θ * E) / Y a n k := by
        simp only [θ]; field_simp; ring
    _ ≤ log Z / Y a n k := by
        gcongr; linarith

end
end Okamoto
