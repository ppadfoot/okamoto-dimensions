import Okamoto.Range3
/-!
# Continuity of the information rate in the law

For affine systems with the same maps and a continuously varying positive law:
* finite entropies, averaged grid entropies and `𝓗_s(T)` are continuous in the law
  (the last by the uniform error-flag approximation at each fixed mesh);
* `I_* = sup_s f(s)` is lower semicontinuous, and `I_* = min(Y, h)` (Theorem 4) with
  `h = inf_n H(G_n)/n` is upper semicontinuous; hence `I_*` is continuous.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Finset

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α] {T : Type*} [TopologicalSpace T]
  [FirstCountableTopology T]

lemma continuous_mass (P : T → Ω → ℝ) (hP : ∀ ω, Continuous fun t => P t ω) (X : Ω → α)
    (a : α) : Continuous fun t => mass (P t) X a := by
  unfold mass; exact continuous_finsetSum _ fun ω _ => hP ω

lemma continuous_ent (P : T → Ω → ℝ) (hP : ∀ ω, Continuous fun t => P t ω) (X : Ω → α) :
    Continuous fun t => ent (P t) X := by
  unfold ent
  exact continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp (continuous_mass P hP X a)

lemma continuous_avgEnt (P : T → Ω → ℝ) (hP : ∀ ω, Continuous fun t => P t ω)
    (hP0 : ∀ t ω, 0 ≤ P t ω) (hP1 : ∀ t, ∑ ω, P t ω = 1) (U : Ω → ℝ) (s : ℝ) :
    Continuous fun t => avgEnt (P t) U s := by
  unfold avgEnt
  refine Continuous.div_const ?_ s
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ => log (Fintype.card Ω)) (fun t => ?_) (fun t => ?_) intervalIntegrable_const ?_
  · exact (measurable_gridEnt (P t) U s).aestronglyMeasurable
  · refine Eventually.of_forall fun b _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gridEnt_nonneg (hP0 t) (hP1 t) s b)]
    exact gridEnt_le (hP0 t) (hP1 t) s b
  · exact Eventually.of_forall fun b _ => continuous_ent P hP _

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma trn_eq_of (S S' : AffSys ι) (hu : S.u = S'.u) (hl : S.l = S'.l) : S.trn = S'.trn := by
  funext w
  induction w with
  | nil => rfl
  | cons i w ih => simp only [trn, ih, hu, hl]

lemma slp_eq_of (S S' : AffSys ι) (hl : S.l = S'.l) : S.slp = S'.slp := by
  funext w
  induction w with
  | nil => rfl
  | cons i w ih => simp only [slp, ih, hl]

lemma rmax_eq_of (S S' : AffSys ι) (hl : S.l = S'.l) : S.rmax = S'.rmax := by
  unfold rmax; simp only [hl]

lemma Tvar_eq_of (S S' : AffSys ι) (hu : S.u = S'.u) (hl : S.l = S'.l) (m : ℕ) :
    S.Tvar m = S'.Tvar m := by
  unfold Tvar; rw [trn_eq_of S S' hu hl]

lemma emapS_eq_of (S S' : AffSys ι) (hu : S.u = S'.u) (hl : S.l = S'.l) (n : ℕ) :
    S.emapS n = S'.emapS n := by
  unfold emapS; rw [trn_eq_of S S' hu hl, slp_eq_of S S' hl]

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] (S : T → AffSys ι) (t0 : T)
  (hu : ∀ t, (S t).u = (S t0).u) (hl : ∀ t, (S t).l = (S t0).l)
  (hp : ∀ i, Continuous fun t => (S t).p i)

include hp in
lemma continuous_iidP (m : ℕ) (ω : Fin m → ι) : Continuous fun t => iidP (S t).p m ω :=
  continuous_finsetProd _ fun i _ => hp (ω i)

include hu hl hp in
theorem continuous_HT {s : ℝ} (hs : 0 < s) : Continuous fun t => (S t).HT s := by
  refine TendstoUniformly.continuous
    (F := fun m t => avgEnt (iidP (S t).p m) ((S t0).Tvar m) s) (p := atTop) ?_
    (Eventually.of_forall fun m => continuous_avgEnt _ (continuous_iidP S hp m)
      (fun t => iidP_nonneg (S t).p_nonneg m) (fun t => iidP_sum (S t).p_sum m) _ s).frequently
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(S t0).eventually_rmax_small hs,
    ((S t0).tendsto_rmax_pow_div hs).eventually (gt_mem_nhds hε)] with m hm1 hm2 t
  have hr := rmax_eq_of (S t) (S t0) (hl t)
  have := (S t).HT_close hs (m := m) (by rw [hr]; exact hm1)
  rw [Tvar_eq_of (S t) (S t0) (hu t) (hl t), hr] at this
  rw [Real.dist_eq]
  exact this.trans_lt hm2

include hu hl hp in
theorem continuous_frate {s : ℝ} (hs : 0 < s) : Continuous fun t => (S t).frate s := by
  unfold frate
  simp only [hl t0 ▸ hl]
  refine (continuous_HT S t0 hu hl hp hs).sub (continuous_finsetSum _ fun i _ => ?_)
  have hli := (S t0).abs_l_pos i
  have : Continuous fun t => (S t).HT (s / |(S t0).l i|) :=
    continuous_HT S t0 hu hl hp (div_pos hs hli)
  exact (hp i).mul this

include hu hl hp in
theorem lowerSemicontinuous_Istar : LowerSemicontinuous fun t => (S t).Istar := by
  unfold Istar
  exact lowerSemicontinuous_ciSup (fun t => (S t).bddAbove_frate)
    fun s => (continuous_frate S t0 hu hl hp s.2).lowerSemicontinuous

include hp in
theorem continuous_chi (hl : ∀ t, (S t).l = (S t0).l) : Continuous fun t => (S t).chi := by
  unfold chi
  refine continuous_finsetSum _ fun i _ => (hp i).mul ?_
  exact continuous_const.congr fun t => by rw [hl t]

include hp in
theorem continuous_Hp : Continuous fun t => (S t).Hp := by
  unfold Hp
  exact continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (hp i)

include hu hl hp in
theorem upperSemicontinuous_hrate : UpperSemicontinuous fun t => (S t).hrate := by
  have e : ∀ t, (S t).hrate = ⨅ n : Set.Ici (1:ℕ), (S t).hS n / n := by
    intro t; unfold hrate; rw [sInf_image']
  simp_rw [e]
  refine upperSemicontinuous_ciInf (fun t => ⟨0, ?_⟩) fun n => ?_
  · rintro _ ⟨n, rfl⟩; exact div_nonneg ((S t).hS_nonneg n) (Nat.cast_nonneg _)
  · refine Continuous.upperSemicontinuous (Continuous.div_const ?_ _)
    unfold hS
    refine (continuous_ent (fun t => iidP (S t).p n) (continuous_iidP S hp n) ((S t0).emapS n)).congr
      fun t => ?_
    rw [emapS_eq_of (S t) (S t0) (hu t) (hl t)]

include hu hl hp in
/-- **The first-block information is continuous in the law.** -/
theorem continuous_Istar : Continuous fun t => (S t).Istar := by
  refine continuous_iff_lower_upperSemicontinuous.mpr ⟨lowerSemicontinuous_Istar S t0 hu hl hp, ?_⟩
  have e : ∀ t, (S t).Istar = (S t).chi ⊓ (S t).hrate := fun t => (S t).Istar_eq_min
  simp_rw [e]
  exact (continuous_chi S t0 hp hl).upperSemicontinuous.inf (upperSemicontinuous_hrate S t0 hu hl hp)

end AffSys

/-- Continuity of `F(P, e) = H/X + (1/Y - 1/X)_+ min(e, Y)` in its arguments. -/
lemma continuous_Ffun {N : ℕ} {H Y E : T → ℝ} (hH : Continuous H) (hY : Continuous Y)
    (hE : Continuous E) (hY0 : ∀ t, 0 < Y t) :
    Continuous fun t => Ffun N (H t) (Y t) (E t) := by
  unfold Ffun
  refine (hH.div_const _).add ((continuous_const.max ?_).mul (hE.min hY))
  exact (continuous_const.div hY fun t => (hY0 t).ne').sub continuous_const

end
end Okamoto.Info
