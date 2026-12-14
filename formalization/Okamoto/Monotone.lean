import Okamoto.Graph

namespace Okamoto
noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology

theorem graph_fst (a : ℝ) : Prod.fst '' graph a = I := by
  rw [graph, image_image]
  exact image_id _

theorem graph_dim_lower (a : ℝ) : 1 ≤ dimH (graph a) := by
  have h := LipschitzWith.prod_fst.dimH_image_le (graph a)
  have he : (interior I).Nonempty := by
    rw [I,interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  simpa only [graph_fst,Real.dimH_of_nonempty_interior he, Module.finrank_self, Nat.cast_one] using h

theorem graph_dim_of_mono {a : ℝ} (h : MonotoneOn (fn a) I) : dimH (graph a) = 1 := by
  let f : graph a → ℝ := fun z => z.val.1 + z.val.2
  have hf : AntilipschitzWith 1 f := by
    rw [antilipschitzWith_iff_le_mul_dist]
    rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
    simp only [f,Subtype.dist_eq,Prod.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,max_le_iff]
    rcases le_total x y with hxy | hyx
    · have h' := h hx hy hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonpos (sub_nonpos.mpr h'),
        abs_of_nonpos (sub_nonpos.mpr (add_le_add hxy h'))]
      constructor <;> linarith
    · have h' := h hy hx hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_of_nonneg (sub_nonneg.mpr h'),
        abs_of_nonneg (sub_nonneg.mpr (add_le_add hyx h'))]
      constructor <;> linarith
  apply le_antisymm _ (graph_dim_lower _)
  have he := isometry_subtype_coe.dimH_image (univ : Set (graph a))
  rw [Subtype.coe_image_univ] at he
  rw [he]
  exact (hf.le_dimH_image univ).trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)

variable {a : ℝ} (ha : 0 < a) (hm : a ≤ 1/2)
include ha hm

lemma approx_mono (n : ℕ) : MonotoneOn (approx a n) I := by
  induction n with
  | zero => exact fun _ _ _ _ h => h
  | succ n ih =>
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    obtain ⟨i,u,hu,rfl⟩ := has_digit hx
    obtain ⟨j,v,hv,rfl⟩ := has_digit hy
    have hc : 0 ≤ 1-2*a := by linarith
    rw [approx_hor _ _ _ hu,approx_hor _ _ _ hv]
    unfold hor at hxy
    rcases lt_trichotomy i.val j.val with h | h | h
    · have ha1 : a < 1 := by linarith
      obtain ⟨p,q⟩ := approx_mem ha ha1 n hu
      obtain ⟨r,s⟩ := approx_mem ha ha1 n hv
      have l1 := mul_le_mul_of_nonneg_left q ha.le
      have l2 := mul_nonneg ha.le r
      have l3 := mul_le_mul_of_nonneg_left q hc
      have l4 := mul_nonneg hc r
      fin_cases i <;> fin_cases j <;> (try (exfalso; revert h; norm_num; done)) <;>
        norm_num [vert] <;> linarith
    · obtain rfl := Fin.ext h
      have h' := ih hu hv (show u ≤ v by linarith)
      have p := mul_le_mul_of_nonneg_left h' ha.le
      have q := mul_le_mul_of_nonneg_left h' hc
      fin_cases i <;> norm_num [vert] <;> linarith
    · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
      linarith [hu.1,hv.2]

theorem fn_mono : MonotoneOn (fn a) I := by
  intro x hx y hy hxy
  have ha1 : a < 1 := by linarith
  exact le_of_tendsto_of_tendsto (approx_tendsto ha ha1 hx) (approx_tendsto ha ha1 hy)
    (.of_forall fun n => approx_mono ha hm n hx hy hxy)

theorem graph_dim_one : dimH (graph a) = 1 := graph_dim_of_mono (fn_mono ha hm)

end
end Okamoto
