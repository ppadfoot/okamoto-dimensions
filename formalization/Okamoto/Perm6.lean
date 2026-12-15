import Okamoto.Perm5
/-!
# Theorem 21, the uniform coding law: exact dimension `d_G`

See `Perm5` for the strategy.  `Kmeas_exact` is the statement.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory Info Info.AffSys
open scoped ENNReal NNReal Topology

/-- Ball masses at scales `o(m)` levels apart. -/
lemma seq_sandwich {F G : ℕ → ℝ} {e : ℕ → ℕ} {D : ℝ} (hFpos : ∀ n, 0 < F n)
    (hGpos : ∀ n, 0 < G n) (hFanti : Antitone F) (he : Monotone e)
    (heo : Tendsto (fun m => (e m : ℝ) / m) atTop (𝓝 0))
    (h1 : ∀ᶠ m in atTop, G (m + e m) ≤ F m) (h2 : ∀ᶠ m in atTop, F (m + e m) ≤ G m)
    (hG : Tendsto (fun n => -log (G n) / n) atTop (𝓝 D)) :
    Tendsto (fun n => -log (F n) / n) atTop (𝓝 D) := by
  -- index sequences
  have hhalf : ∀ᶠ m : ℕ in atTop, (e m : ℝ) ≤ m / 2 := by
    filter_upwards [heo.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      eventually_gt_atTop 0] with m hm hm0
    have : (0:ℝ) < m := by exact_mod_cast hm0
    rw [div_lt_iff₀ this] at hm; linarith
  have hle : ∀ᶠ m : ℕ in atTop, e m ≤ m := by
    filter_upwards [hhalf, eventually_gt_atTop 0] with m hm hm0
    have : (e m : ℝ) ≤ m := by have : (0:ℝ) < m := by exact_mod_cast hm0
                               linarith
    exact_mod_cast this
  have hplus : Tendsto (fun m => m + e m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right m (e m)) tendsto_id
  have hminus : Tendsto (fun m => m - e m) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_div_const
      (by norm_num : (0:ℝ) < 2))
    filter_upwards [hhalf, hle] with m hm hm'
    rw [Nat.cast_sub hm']; linarith
  have hr1 : Tendsto (fun m : ℕ => ((m + e m : ℕ) : ℝ) / m) atTop (𝓝 1) := by
    have := heo.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast; field_simp
  have hr2 : Tendsto (fun m : ℕ => ((m - e m : ℕ) : ℝ) / m) atTop (𝓝 1) := by
    have := heo.const_sub 1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hle] with m hm hm'
    have : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Nat.cast_sub hm']; field_simp
  have hu : Tendsto (fun m : ℕ => -log (G (m + e m)) / ((m + e m : ℕ) : ℝ) *
      (((m + e m : ℕ) : ℝ) / m)) atTop (𝓝 (D * 1)) := (hG.comp hplus).mul hr1
  have hl : Tendsto (fun m : ℕ => -log (G (m - e m)) / ((m - e m : ℕ) : ℝ) *
      (((m - e m : ℕ) : ℝ) / m)) atTop (𝓝 (D * 1)) := (hG.comp hminus).mul hr2
  rw [mul_one] at hu hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · -- lower bound
    have h2' := hminus.eventually h2
    filter_upwards [h2', hle, eventually_gt_atTop 0, hminus.eventually (eventually_gt_atTop 0)]
      with m hm hm' hm0 hmm0
    have hmm : (m - e m) + e (m - e m) ≤ m := by
      have := he (Nat.sub_le m (e m)); omega
    have hF : F m ≤ G (m - e m) := (hFanti hmm).trans hm
    have hlog : -log (G (m - e m)) ≤ -log (F m) := neg_le_neg (log_le_log (hFpos m) hF)
    have hm0' : (0:ℝ) < m := by exact_mod_cast hm0
    have hmm0' : (0:ℝ) < ((m - e m : ℕ) : ℝ) := by exact_mod_cast hmm0
    rw [div_mul_div_cancel₀ hmm0'.ne']
    exact div_le_div_of_nonneg_right hlog hm0'.le
  · -- upper bound
    filter_upwards [h1, eventually_gt_atTop 0] with m hm hm0
    have hlog : -log (F m) ≤ -log (G (m + e m)) := neg_le_neg (log_le_log (hGpos _) hm)
    have hm0' : (0:ℝ) < m := by exact_mod_cast hm0
    have hme : (0:ℝ) < ((m + e m : ℕ) : ℝ) := by positivity
    rw [div_mul_div_cancel₀ hme.ne']
    exact div_le_div_of_nonneg_right hlog hm0'.le

variable {a : ℝ}

/-- Points of the graph measure. -/
def Psi (a : ℝ) (ω : Code) : Plane := (tv ω, fn a (tv ω))

/-- Points of the uniform coding law of `K_σ`, parametrized by the graph code. -/
def Phi' (a : ℝ) (pm : ℕ → Equiv.Perm Digit) (ω : Code) : Plane :=
  (tv (pact (pinv pm) ω), fn a (tv ω))

/-- Cylinders: prefix of length `m` and height within `r`. -/
def Cyl (a : ℝ) (ω : Code) (m : ℕ) (r : ℝ) : Set Code :=
  {ζ | cpre ζ m = cpre ω m ∧ |fn a (tv ζ) - fn a (tv ω)| ≤ r}

lemma abs_tv_sub_le {ζ ω : Code} {m : ℕ} (h : cpre ζ m = cpre ω m) : |tv ζ - tv ω| ≤ mesh m := by
  have h1 := tv_col ζ m
  have h2 := tv_col ω m
  rw [h] at h1
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma Cyl_sub_Psi {ω : Code} {m : ℕ} {r : ℝ} (hr : mesh m ≤ r) :
    Cyl a ω m r ⊆ Psi a ⁻¹' closedBall (Psi a ω) r := by
  rintro ζ ⟨h1, h2⟩
  rw [mem_preimage, mem_closedBall, Psi, Psi, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le ((abs_tv_sub_le h1).trans hr) h2

lemma Cyl_sub_Phi' (pm : ℕ → Equiv.Perm Digit) {ω : Code} {m : ℕ} {r : ℝ} (hr : mesh m ≤ r) :
    Cyl a ω m r ⊆ Phi' a pm ⁻¹' closedBall (Phi' a pm ω) r := by
  rintro ζ ⟨h1, h2⟩
  rw [mem_preimage, mem_closedBall, Phi', Phi', Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le ((abs_tv_sub_le (cpre_pact_eq h1)).trans hr) h2

lemma Psi_sub_Cyl {ω : Code} {m : ℕ} (hg : ω ∉ badSet m) {r : ℝ} (hr : r < mesh (m + mlen m)) :
    Psi a ⁻¹' closedBall (Psi a ω) r ⊆ Cyl a ω m r := by
  intro ζ hζ
  rw [mem_preimage, mem_closedBall, Psi, Psi, Prod.dist_eq, max_le_iff, Real.dist_eq,
    Real.dist_eq] at hζ
  obtain ⟨g0, g2⟩ := good_spec hg
  exact ⟨cpre_eq_of_close g0 g2 (hζ.1.trans_lt hr), hζ.2⟩

lemma Phi'_sub_Cyl (pm : ℕ → Equiv.Perm Digit) {ω : Code} {m : ℕ}
    (hg : pact (pinv pm) ω ∉ badSet m) {r : ℝ} (hr : r < mesh (m + mlen m)) :
    Phi' a pm ⁻¹' closedBall (Phi' a pm ω) r ⊆ Cyl a ω m r := by
  intro ζ hζ
  rw [mem_preimage, mem_closedBall, Phi', Phi', Prod.dist_eq, max_le_iff, Real.dist_eq,
    Real.dist_eq] at hζ
  obtain ⟨g0, g2⟩ := good_spec hg
  have h := cpre_eq_of_close g0 g2 (hζ.1.trans_lt hr)
  have := cpre_pact_eq (pm := pm) h
  rw [pact_pinv, pact_pinv] at this
  exact ⟨this, hζ.2⟩

lemma measurable_Psi (ha0 : 0 < a) (ha1 : a < 1) : Measurable (Psi a) :=
  continuous_tv.measurable.prodMk (measurable_fn_tv ha0 ha1)

lemma measurable_Phi' (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) :
    Measurable (Phi' a pm) :=
  (continuous_tv.measurable.comp (measurable_pact _)).prodMk (measurable_fn_tv ha0 ha1)

lemma Kmeas_eq (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) :
    Kmeas a pm = unifC.map (Phi' a pm) := by
  conv_rhs => rw [← unifC_pact pm]
  rw [Measure.map_map (measurable_Phi' ha0 ha1 pm) (measurable_pact pm), Kmeas]
  congr 1; funext ω; simp [Phi', pinv_pact]

lemma dGmeas_Psi (ha0 : 0 < a) (ha1 : a < 1) : dGmeas a = unifC.map (Psi a) :=
  dGmeas_unifC ha0 ha1

lemma exp_mesh (n : ℕ) : exp (-(n * log 3)) = mesh n := by
  rw [mesh, one_div, ← exp_log (show (0:ℝ) < 3 ^ n by positivity), ← exp_neg, log_pow]

/-- **Theorem 21, the graph law.** The uniform coding law of `K_σ` is exact dimensional of
dimension `d_G`. -/
theorem Kmeas_exact (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) {dG : ℝ}
    (hdG : ExactDim (dGmeas a) dG) : ExactDim (Kmeas a pm) dG := by
  have hPsi := measurable_Psi ha0 ha1
  have hPhi := measurable_Phi' ha0 ha1 pm
  have hfG : IsFiniteMeasure (dGmeas a) := by have := isProb_dGmeas ha0 ha1; infer_instance
  -- the almost sure properties of graph codes
  have E1 := ae_eventually_good
  have E2 : ∀ᵐ ω ∂unifC, ∀ᶠ m in atTop, pact (pinv pm) ω ∉ badSet m :=
    (measurePreserving_pact (pinv pm)).quasiMeasurePreserving.ae ae_eventually_good
  have E3 : ∀ᵐ ω ∂unifC, Tendsto (fun r => log ((dGmeas a).real (closedBall (Psi a ω) r)) /
      log r) (𝓝[>] 0) (𝓝 dG) := by
    have := hdG; unfold ExactDim at this; rw [dGmeas_Psi ha0 ha1] at this ⊢
    exact ae_of_ae_map hPsi.aemeasurable this
  have E4 : ∀ᵐ ω ∂unifC, ∀ r : ℝ, 0 < r → 0 < dGmeas a (closedBall (Psi a ω) r) := by
    have := ae_ball_pos (dGmeas a); rw [dGmeas_Psi ha0 ha1] at this ⊢
    exact ae_of_ae_map hPsi.aemeasurable this
  set e : ℕ → ℕ := fun m => mlen m + 1
  have he : Monotone e := fun m n h => Nat.add_le_add_right (mlen_mono h) 1
  have key : ∀ᵐ ω ∂unifC, (∀ n : ℕ, 0 < (Kmeas a pm) (closedBall (Phi' a pm ω) (mesh n))) ∧
      Tendsto (fun n : ℕ => -log ((Kmeas a pm).real (closedBall (Phi' a pm ω) (mesh n))) / n)
        atTop (𝓝 (log 3 * dG)) := by
    filter_upwards [E1, E2, E3, E4] with ω h1 h2 h3 h4
    set K := Kmeas a pm
    set Gm := dGmeas a
    have hK : K = unifC.map (Phi' a pm) := Kmeas_eq ha0 ha1 pm
    have hGm : Gm = unifC.map (Psi a) := dGmeas_Psi ha0 ha1
    have hKfin : IsFiniteMeasure K := by rw [hK]; infer_instance
    set F : ℕ → ℝ := fun n => K.real (closedBall (Phi' a pm ω) (mesh n))
    set G : ℕ → ℝ := fun n => Gm.real (closedBall (Psi a ω) (mesh n))
    have hKball : ∀ r, K (closedBall (Phi' a pm ω) r) =
        unifC (Phi' a pm ⁻¹' closedBall (Phi' a pm ω) r) := fun r => by
      rw [hK, Measure.map_apply hPhi measurableSet_closedBall]
    have hGball : ∀ r, Gm (closedBall (Psi a ω) r) =
        unifC (Psi a ⁻¹' closedBall (Psi a ω) r) := fun r => by
      rw [hGm, Measure.map_apply hPsi measurableSet_closedBall]
    have hmr : ∀ m, mesh (m + e m) < mesh (m + mlen m) := fun m => by
      unfold mesh; simp only [e]
      exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hme : ∀ m, mesh (m + e m) ≤ mesh m := fun m => mesh_anti (Nat.le_add_right _ _)
    -- the two sandwich inequalities, in measures
    have s1 : ∀ᶠ m in atTop, Gm (closedBall (Psi a ω) (mesh (m + e m))) ≤
        K (closedBall (Phi' a pm ω) (mesh m)) := by
      filter_upwards [h1] with m hm
      rw [hGball, hKball]
      calc unifC (Psi a ⁻¹' closedBall (Psi a ω) (mesh (m + e m)))
          ≤ unifC (Cyl a ω m (mesh (m + e m))) := measure_mono (Psi_sub_Cyl hm (hmr m))
        _ ≤ unifC (Cyl a ω m (mesh m)) := measure_mono fun ζ hζ => ⟨hζ.1, hζ.2.trans (hme m)⟩
        _ ≤ unifC (Phi' a pm ⁻¹' closedBall (Phi' a pm ω) (mesh m)) :=
            measure_mono (Cyl_sub_Phi' pm le_rfl)
    have s2 : ∀ᶠ m in atTop, K (closedBall (Phi' a pm ω) (mesh (m + e m))) ≤
        Gm (closedBall (Psi a ω) (mesh m)) := by
      filter_upwards [h2] with m hm
      rw [hGball, hKball]
      calc unifC (Phi' a pm ⁻¹' closedBall (Phi' a pm ω) (mesh (m + e m)))
          ≤ unifC (Cyl a ω m (mesh (m + e m))) := measure_mono (Phi'_sub_Cyl pm hm (hmr m))
        _ ≤ unifC (Cyl a ω m (mesh m)) := measure_mono fun ζ hζ => ⟨hζ.1, hζ.2.trans (hme m)⟩
        _ ≤ unifC (Psi a ⁻¹' closedBall (Psi a ω) (mesh m)) := measure_mono (Cyl_sub_Psi le_rfl)
    have hGpos : ∀ n, 0 < G n := fun n =>
      ENNReal.toReal_pos (h4 _ (mesh_pos n)).ne' (measure_ne_top _ _)
    have hKpos : ∀ n, 0 < K (closedBall (Phi' a pm ω) (mesh n)) := by
      intro n
      obtain ⟨m, hm⟩ := (s1.and (eventually_ge_atTop n)).exists
      exact (h4 _ (mesh_pos _)).trans_le (hm.1.trans
        (measure_mono (closedBall_subset_closedBall (mesh_anti hm.2))))
    have hFpos : ∀ n, 0 < F n := fun n =>
      ENNReal.toReal_pos (hKpos n).ne' (measure_ne_top _ _)
    have hFanti : Antitone F := fun m n hmn =>
      measureReal_mono (closedBall_subset_closedBall (mesh_anti hmn)) (measure_ne_top _ _)
    have hGlim : Tendsto (fun n : ℕ => -log (G n) / n) atTop (𝓝 (log 3 * dG)) := by
      have := h3.comp (tendsto_mesh_nhdsGT tendsto_id)
      have hc : Tendsto (fun n : ℕ => log (G n) / log (mesh n) * log 3) atTop
          (𝓝 (dG * log 3)) := this.mul_const _
      rw [mul_comm] at hc
      refine hc.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hl3 : log 3 ≠ 0 := (log_pos (by norm_num)).ne'
      simp only [Function.comp, id, G]
      rw [log_mesh]; field_simp
    refine ⟨hKpos, seq_sandwich hFpos hGpos hFanti he tendsto_mlen_div
      (s1.mono fun m hm => ENNReal.toReal_mono (measure_ne_top _ _) hm)
      (s2.mono fun m hm => ENNReal.toReal_mono (measure_ne_top _ _) hm) hGlim⟩
  have hK : Kmeas a pm = unifC.map (Phi' a pm) := Kmeas_eq ha0 ha1 pm
  have := exact_of_seq unifC hPhi (c := log 3) (d := dG) (log_pos (by norm_num))
    (key.mono fun ω h n => by rw [exp_mesh, ← hK]; exact h.1 n)
    (key.mono fun ω h => by simp_rw [exp_mesh, ← hK]; exact h.2)
  unfold ExactDim; rw [hK]; exact this

/-- **Theorem 21, the height law.** The heights of the uniform coding law of `K_σ` are exact
dimensional of dimension `d_V`. -/
theorem Kmeas_heights_exact (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) {dV : ℝ}
    (hdV : ExactDim (dVmeas a) dV) : ExactDim ((Kmeas a pm).map Prod.snd) dV := by
  rw [Kmeas_heights ha0 ha1 pm]; exact hdV

end
end Okamoto
