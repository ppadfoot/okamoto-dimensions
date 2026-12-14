import Okamoto.RateStop

/-! # `I_* ≤ h` (Section 3)

At depth `n`, the identity for `f` expands to
`Σ_{j<n} E f(s e^{S_j}) = 𝓗_s(T) - E 𝓗_{s e^{S_n}}(T)`, which is the averaged
information between the first `n` letters and the grid label. The label depends
on the letters only through the exact map `G_n`, so the information is at most
`H(G_n)`. Letting `s ↓ 0` gives `n I_* ≤ H(G_n)`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter
open scoped Topology

section general
variable {Ω₁ Ω₂ β γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq β] [DecidableEq γ]
  [DecidableEq Ω₁] [DecidableEq Ω₂]

/-- A label depending on the first coordinate only through `G` carries at most
`H(G)` information about it. -/
lemma minfo_fst_le_ent {P₁ : Ω₁ → ℝ} {P₂ : Ω₂ → ℝ} (hP1 : ∀ ω, 0 ≤ P₁ ω) (hP2 : ∀ ω, 0 ≤ P₂ ω)
    (h1 : ∑ ω, P₁ ω = 1) (h2 : ∑ ω, P₂ ω = 1) (G : Ω₁ → β) (F : β → Ω₂ → γ) :
    minfo (prodW P₁ P₂) (fun q => q.1) (fun q => F (G q.1) q.2) ≤ ent P₁ G := by
  have hP := prodW_nonneg hP1 hP2
  have hs : ∑ q, prodW P₁ P₂ q = 1 := by rw [sum_prodW, h1, h2, one_mul]
  have hdp := minfo_comp_le (X := fun q : Ω₁ × Ω₂ => q.1)
    (Y := fun q : Ω₁ × Ω₂ => (G q.1, q.2)) hP hs (fun x => F x.1 x.2)
  refine hdp.trans (le_of_eq ?_)
  unfold minfo
  have e1 : ent (prodW P₁ P₂) (fun q => q.1) = ent P₁ id := by
    have := ent_prodW_fst (P₁ := P₁) h2 (id : Ω₁ → Ω₁); simpa only [id] using this
  have e2 : ent (prodW P₁ P₂) (fun q => (G q.1, q.2)) = ent P₁ G + ent P₂ id := by
    have := ent_prodW_pair hP1 hP2 h1 h2 G (id : Ω₂ → Ω₂); simpa only [id] using this
  have e3 : ent (prodW P₁ P₂) (pr (fun q => q.1) (fun q => (G q.1, q.2))) =
      ent P₁ id + ent P₂ id := by
    have := ent_prodW_pair hP1 hP2 h1 h2 (id : Ω₁ → Ω₁) (id : Ω₂ → Ω₂)
    simp only [id] at this
    rw [← this]
    exact ent_congr fun q q' => by
      simp only [pr, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [h1], h3⟩
  rw [e1, e2, e3]; ring

end general

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

namespace AffSys

/-- The exact map of a word: signed slope and translation. -/
def emapS (n : ℕ) (w : Fin n → ι) : ℝ × ℝ := (S.slp (List.ofFn w), S.trn (List.ofFn w))

/-- Entropy of the exact map `G_n`. -/
def hS (n : ℕ) : ℝ := ent (iidP S.p n) (S.emapS n)

lemma slp_ne (w : List ι) : S.slp w ≠ 0 := by
  induction w with
  | nil => simp [slp]
  | cons i w ih => exact mul_ne_zero (S.l_ne i) ih

/-- Averaged information between the first `n` letters and the grid label of
`T_{n+m}`. -/
def Jn (n m : ℕ) (s : ℝ) : ℝ :=
  Jinfo (prodW (iidP S.p n) (iidP S.p m)) (fun q => q.1)
    (fun q => S.Tvar (n+m) (appendEquiv n m ι q)) s

lemma prodW_iid_nonneg (n m : ℕ) (q : (Fin n → ι) × (Fin m → ι)) :
    0 ≤ prodW (iidP S.p n) (iidP S.p m) q :=
  prodW_nonneg (iidP_nonneg S.p_nonneg n) (iidP_nonneg S.p_nonneg m) q

lemma prodW_iid_sum (n m : ℕ) : ∑ q, prodW (iidP S.p n) (iidP S.p m) q = 1 := by
  rw [sum_prodW, iidP_sum S.p_sum, iidP_sum S.p_sum, one_mul]

/-- The `n`-step identity at finite depth. -/
theorem avgEnt_block {s : ℝ} (hs : 0 < s) (n m : ℕ) :
    avgEnt (iidP S.p (n+m)) (S.Tvar (n+m)) s = S.Jn n m s +
      ∑ w, iidP S.p n w * avgEnt (iidP S.p m) (S.Tvar m) (s / |S.slp (List.ofFn w)|) := by
  have hp := S.p_nonneg
  have hp1 := S.p_sum
  rw [← avgEnt_equiv (appendEquiv n m ι), S.iidP_comp_append n m]
  have hpt : ∀ b, gridEnt (prodW (iidP S.p n) (iidP S.p m)) (S.Tvar (n+m) ∘ appendEquiv n m ι) s b =
      minfo (prodW (iidP S.p n) (iidP S.p m)) (fun q => q.1)
        (lab (fun q => S.Tvar (n+m) (appendEquiv n m ι q)) s b) +
      ∑ w, iidP S.p n w * gridEnt (iidP S.p m)
        (fun v => S.slp (List.ofFn w) * S.Tvar m v + S.trn (List.ofFn w)) s b := by
    intro b
    have h := minfo_prodW_first (iidP_nonneg hp n) (iidP_sum hp1 n) (iidP_nonneg hp m)
      (iidP_sum hp1 m)
      (fun w v => ⌊(S.trn (List.ofFn w) + S.slp (List.ofFn w) * S.Tvar m v + b) / s⌋)
    have e : ∀ w : Fin n → ι, gridEnt (iidP S.p m) (fun v => S.slp (List.ofFn w) * S.Tvar m v +
        S.trn (List.ofFn w)) s b = ent (iidP S.p m)
          (fun v => ⌊(S.trn (List.ofFn w) + S.slp (List.ofFn w) * S.Tvar m v + b) / s⌋) := by
      intro w; unfold gridEnt; congr 1; funext v; congr 2; ring
    have e2 : ∀ q : (Fin n → ι) × (Fin m → ι), S.Tvar (n+m) (appendEquiv n m ι q) =
        S.trn (List.ofFn q.1) + S.slp (List.ofFn q.1) * S.Tvar m q.2 := by
      intro q; rw [show q = (q.1, q.2) from rfl, S.Tvar_append]; rfl
    simp only [e]
    rw [gridEnt_eq_lab]
    unfold lab
    simp only [Function.comp, e2] at h ⊢
    linarith
  have hint_w : ∀ w : Fin n → ι, IntervalIntegrable (fun b => iidP S.p n w * gridEnt (iidP S.p m)
      (fun v => S.slp (List.ofFn w) * S.Tvar m v + S.trn (List.ofFn w)) s b) volume 0 s := fun w =>
    (intervalIntegrable_gridEnt (iidP_nonneg hp m) (iidP_sum hp1 m) s 0 s).const_mul _
  have hsumfun : (fun b => ∑ w, iidP S.p n w * gridEnt (iidP S.p m)
      (fun v => S.slp (List.ofFn w) * S.Tvar m v + S.trn (List.ofFn w)) s b) =
      ∑ w, (fun b => iidP S.p n w * gridEnt (iidP S.p m)
        (fun v => S.slp (List.ofFn w) * S.Tvar m v + S.trn (List.ofFn w)) s b) := by
    funext b; simp only [Finset.sum_apply]
  have hsumint : IntervalIntegrable (fun b => ∑ w, iidP S.p n w * gridEnt (iidP S.p m)
      (fun v => S.slp (List.ofFn w) * S.Tvar m v + S.trn (List.ofFn w)) s b) volume 0 s := by
    rw [hsumfun]; exact IntervalIntegrable.sum _ fun w _ => hint_w w
  rw [avgEnt, intervalIntegral.integral_congr (fun b _ => hpt b),
    integral_add (intervalIntegrable_minfo_lab (S.prodW_iid_nonneg n m) (S.prodW_iid_sum n m) s 0 s)
      hsumint, add_div, intervalIntegral.integral_finsetSum fun w _ => hint_w w, sum_div]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_div_assoc, ← avgEnt,
    avgEnt_affine hs (S.slp_ne _)]

lemma Tvar_append' (n m : ℕ) (q : (Fin n → ι) × (Fin m → ι)) :
    S.Tvar (n+m) (appendEquiv n m ι q) =
      S.trn (List.ofFn q.1) + S.slp (List.ofFn q.1) * S.Tvar m q.2 := by
  obtain ⟨u, v⟩ := q; exact S.Tvar_append n m u v

/-- `J_s(first n letters; T_{n+m}) ≤ H(G_n)`. -/
theorem Jn_le_hS {s : ℝ} (hs : 0 < s) (n m : ℕ) : S.Jn n m s ≤ S.hS n := by
  unfold Jn
  rw [Jinfo, div_le_iff₀ hs]
  have hpt : ∀ b, minfo (prodW (iidP S.p n) (iidP S.p m)) (fun q => q.1)
      (lab (fun q => S.Tvar (n+m) (appendEquiv n m ι q)) s b) ≤ S.hS n := by
    intro b
    have key := minfo_fst_le_ent (iidP_nonneg S.p_nonneg n) (iidP_nonneg S.p_nonneg m)
      (iidP_sum S.p_sum n) (iidP_sum S.p_sum m) (S.emapS n)
      (fun (g : ℝ × ℝ) (v : Fin m → ι) => ⌊(g.2 + g.1 * S.Tvar m v + b) / s⌋)
    have e2 : lab (fun q : (Fin n → ι) × (Fin m → ι) => S.Tvar (n+m) (appendEquiv n m ι q)) s b =
        fun q => (fun (g : ℝ × ℝ) (v : Fin m → ι) => ⌊(g.2 + g.1 * S.Tvar m v + b) / s⌋)
          (S.emapS n q.1) q.2 := by
      funext q; unfold lab emapS; simp only; rw [S.Tvar_append']
    calc _ = minfo (prodW (iidP S.p n) (iidP S.p m)) (fun q => q.1)
          (fun q => (fun (g : ℝ × ℝ) (v : Fin m → ι) => ⌊(g.2 + g.1 * S.Tvar m v + b) / s⌋)
            (S.emapS n q.1) q.2) := congrArg _ e2
      _ ≤ S.hS n := key
  calc ∫ b in (0:ℝ)..s, minfo (prodW (iidP S.p n) (iidP S.p m)) (fun q => q.1)
        (lab (fun q => S.Tvar (n+m) (appendEquiv n m ι q)) s b) ≤ ∫ b in (0:ℝ)..s, S.hS n :=
        intervalIntegral.integral_mono_on hs.le
          (intervalIntegrable_minfo_lab (S.prodW_iid_nonneg n m) (S.prodW_iid_sum n m) s 0 s)
          intervalIntegrable_const fun b _ => hpt b
    _ = S.hS n * s := by rw [intervalIntegral.integral_const]; simp; ring

/-- `A_n(s) = E 𝓗_{s e^{S_n}}(T)`. -/
def An (n : ℕ) (s : ℝ) : ℝ := ∑ w : Fin n → ι, iidP S.p n w * S.HT (s / |S.slp (List.ofFn w)|)

/-- `E_n(s) = Σ_{j<n} E f(s e^{S_j})`. -/
def En (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ v : Fin j → ι, iidP S.p j v * S.frate (s / |S.slp (List.ofFn v)|)

/-- Reindexing words of length `n+1` by a word of length `n` and a last letter. -/
lemma sum_iid_succ (n : ℕ) (g : (Fin (n+1) → ι) → ℝ) :
    ∑ w', iidP S.p (n+1) w' * g w' =
      ∑ w : Fin n → ι, ∑ i, iidP S.p n w * S.p i * g (appendEquiv n 1 ι (w, fun _ => i)) := by
  rw [← Equiv.sum_comp (appendEquiv n 1 ι), Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm]
  refine sum_congr rfl fun i _ => ?_
  have hc : (Equiv.funUnique (Fin 1) ι).symm i = fun _ => i := by funext j; simp
  rw [hc, iidP_append n 1]
  simp only [prodW, iidP, Fin.prod_univ_one]

lemma slp_append_last (n : ℕ) (w : Fin n → ι) (i : ι) :
    S.slp (List.ofFn (appendEquiv n 1 ι (w, fun _ => i))) = S.slp (List.ofFn w) * S.l i := by
  simp only [appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append]
  rw [show S.slp (List.ofFn w ++ List.ofFn fun _ : Fin 1 => i) =
    S.slp (List.ofFn w) * S.slp (List.ofFn fun _ : Fin 1 => i) by
      induction (List.ofFn w) with
      | nil => simp [slp]
      | cons a v ih => simp only [List.cons_append, slp, ih]; ring]
  simp [slp]

/-- `𝓗_s(T) = E_n(s) + A_n(s)`. -/
theorem HT_expand {s : ℝ} (hs : 0 < s) (n : ℕ) : S.HT s = S.En n s + S.An n s := by
  induction n with
  | zero =>
    simp only [En, An, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Fintype.sum_unique]
    simp [iidP, slp]
  | succ n ih =>
    have hE : S.En (n+1) s = S.En n s +
        ∑ v : Fin n → ι, iidP S.p n v * S.frate (s / |S.slp (List.ofFn v)|) := by
      rw [En, En, Finset.sum_range_succ]
    have hA : S.An n s = ∑ v : Fin n → ι, iidP S.p n v * S.frate (s / |S.slp (List.ofFn v)|) +
        S.An (n+1) s := by
      rw [An, An, S.sum_iid_succ n, ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [S.HT_step (s / |S.slp (List.ofFn w)|), mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [S.slp_append_last, abs_mul, div_div]; ring
    rw [ih, hE, hA]; ring

theorem En_le_hS {s : ℝ} (hs : 0 < s) (n : ℕ) : S.En n s ≤ S.hS n := by
  have hlim : Tendsto (fun m => S.Jn n m s) atTop (𝓝 (S.HT s - S.An n s)) := by
    have hnm : Tendsto (fun m : ℕ => n + m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => le_add_left hm⟩
    have h1 := (S.tendsto_HT hs).comp hnm
    have h2 : Tendsto (fun m => ∑ w : Fin n → ι, iidP S.p n w *
        avgEnt (iidP S.p m) (S.Tvar m) (s / |S.slp (List.ofFn w)|)) atTop (𝓝 (S.An n s)) :=
      tendsto_finsetSum _ fun w _ => (S.tendsto_HT (div_pos hs
        (abs_pos.mpr (S.slp_ne _)))).const_mul _
    refine (h1.sub h2).congr fun m => ?_
    simp only [Function.comp]
    rw [S.avgEnt_block hs n m]; ring
  have := le_of_tendsto hlim (Eventually.of_forall fun m => S.Jn_le_hS hs n m)
  rw [S.HT_expand hs n] at this
  linarith

/-- `n I_* ≤ H(G_n)`. -/
theorem Istar_mul_le_hS (n : ℕ) : n * S.Istar ≤ S.hS n := by
  have hlim : Tendsto (fun s => S.En n s) (𝓝[>] 0) (𝓝 (n * S.Istar)) := by
    have : ∀ j (v : Fin j → ι), Tendsto (fun s => S.frate (s / |S.slp (List.ofFn v)|)) (𝓝[>] 0)
        (𝓝 S.Istar) := by
      intro j v
      have hc : 0 < |S.slp (List.ofFn v)| := abs_pos.mpr (S.slp_ne _)
      refine S.tendsto_frate.comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun s : ℝ => s / |S.slp (List.ofFn v)|) (𝓝 0) (𝓝 0) := by
          have := (continuous_id.div_const |S.slp (List.ofFn v)|).tendsto (0:ℝ)
          simpa using this
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using div_pos hs hc
    have h := tendsto_finsetSum (Finset.range n) fun j _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin j → ι)) fun v _ => (this j v).const_mul
        (iidP S.p j v)
    have e : ∑ j ∈ Finset.range n, ∑ v : Fin j → ι, iidP S.p j v * S.Istar = n * S.Istar := by
      simp only [← sum_mul, iidP_sum S.p_sum, one_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [e] at h
    exact h
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => S.En_le_hS hs n)

/-- The exact map entropy rate `h = inf_{n ≥ 1} H(G_n)/n`. -/
def hrate : ℝ := sInf ((fun n : ℕ => S.hS n / n) '' Set.Ici 1)

lemma hS_nonneg (n : ℕ) : 0 ≤ S.hS n := ent_nonneg (iidP_nonneg S.p_nonneg n) (iidP_sum S.p_sum n)

lemma hrate_le {n : ℕ} (hn : 1 ≤ n) : S.hrate ≤ S.hS n / n :=
  csInf_le ⟨0, by rintro _ ⟨k, _, rfl⟩; exact div_nonneg (S.hS_nonneg k) (Nat.cast_nonneg k)⟩
    ⟨n, hn, rfl⟩

/-- `I_* ≤ h`. -/
theorem Istar_le_hrate : S.Istar ≤ S.hrate := by
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', mul_comm]
  exact S.Istar_mul_le_hS n

end AffSys

end
end Okamoto.Info
