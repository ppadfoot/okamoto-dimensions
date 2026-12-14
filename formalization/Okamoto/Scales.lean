import Okamoto.Rows
import Okamoto.FiniteCover
namespace Okamoto
noncomputable section
open Real Set
variable {a : ℝ} {m n k : ℕ}

def prior (a : ℝ) (m k : ℕ) := ⌊Y a m k / log 3⌋₊

lemma prior_lt (hy : Y a m k < X m) (hm : 0 < m) : prior a m k < m := by
  by_contra! h
  have hp := Real.log_pos (by norm_num : (1:ℝ)<3)
  have h0 : 0 < prior a m k := hm.trans_le h
  have h1 := (Nat.floor_pos (a:=Y a m k / log 3)).mp h0
  have h2 := (le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans h1))
  exact (not_le.mpr hy) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hp.le).trans h2)

lemma prior_ge (h : X n ≤ Y a m k) : n ≤ prior a m k :=
  Nat.le_floor ((le_div_iff₀ (log_pos (by norm_num))).mpr h)

lemma prior_scale (ha : 1/2<a) (ha1 : a<1) (hk : k≤m) (hm : 0<m) :
    height a m k ≤ mesh (prior a m k) ∧ mesh (prior a m k) ≤ 3 * height a m k := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<3)
  have he := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (Y_pos ha ha1 hm hk).le hp.le))
  have hl := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (Y a m k / log 3))
  have hr := height_pos ha m k
  rw [← Real.log_le_log_iff hr (mesh_pos _),← Real.log_le_log_iff (mesh_pos _) (by positivity),
    Real.log_mul (by norm_num) hr.ne',log_mesh]
  unfold prior
  unfold Y at *
  constructor <;> linarith

def strip (a : ℝ) (m k j : ℕ) := Icc ((j:ℝ)*height a m k) (((j:ℝ)+2)*height a m k)
def columnI (n : ℕ) (w : Block) := Icc ((idx w:ℝ)*mesh n) (idx w*mesh n + mesh n)
def threshold (a δ : ℝ) (m k j : ℕ) :=
  exp (δ*Y a m k) * (M a m k j:ℝ)^theta a m k

open scoped Classical in
def neighbors (a δ : ℝ) (m k j l : ℕ) :=
  let n := prior a m k
  (rows a n l).filter (fun i =>
    height a m k ≤ height a n l ∧
    (strip a m k j ∩ strip a n l i).Nonempty ∧
    (M a n l i:ℝ) ≤ threshold a δ m k j)

lemma neighbors_le (ha : 1/2<a) (δ : ℝ) (m k j l : ℕ) :
    (neighbors a δ m k j l).card ≤ 5 := by
  classical
  let n := prior a m k
  have hsub (i : ℕ) (hi : i ∈ neighbors a δ m k j l) :
      height a m k ≤ height a n l ∧ (strip a m k j ∩ strip a n l i).Nonempty :=
    ⟨(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hi).2.2.1⟩
  apply small_spread _ id 4 (injOn_id _)
  intro i hi u hu
  obtain ⟨hh,x,⟨h1,h2⟩,⟨h3,h4⟩⟩ := hsub i hi
  obtain ⟨_,y,⟨g1,g2⟩,⟨g3,g4⟩⟩ := hsub u hu
  have h : (i:ℝ) ≤ u+4 := by
    apply le_of_mul_le_mul_right _ (height_pos ha n l)
    linarith
  change i ≤ u+4
  exact_mod_cast h

def piece (a : ℝ) (m k j l i : ℕ) : Set Plane :=
  let n := prior a m k
  ⋃ w ∈ fiber a n l i, (columnI n w ×ˢ strip a m k j)
def cross (a δ : ℝ) (m k j l : ℕ) : Set Plane :=
  ⋃ i ∈ neighbors a δ m k j l, piece a m k j l i
def layer (a δ : ℝ) (m k : ℕ) : Set Plane :=
  ⋃ j ∈ rows a m k, ⋃ l ∈ Finset.range (m+1), cross a δ m k j l
def flat (a : ℝ) (m : ℕ) : Set Plane :=
  ⋃ w ∈ words m, square (idx w * mesh m) (low a w) (mesh m)

variable {s r δ : ℝ}
lemma cover_cross (ha : 1/2<a) (ha1 : a<1) (hk : k≤m) (hm : 0<m)
    (hr : 3 * height a m k ≤ r) (j l : ℕ) :
    Wrap s r (5 * (threshold a δ m k j * (3 * height a m k)^s)) (cross a δ m k j l) := by
  classical
  let n := prior a m k
  have hp := height_pos ha m k
  have hh := (prior_scale ha ha1 hk hm).2
  have hu (i : ℕ) (hi : i ∈ neighbors a δ m k j l) :
      Wrap s r (threshold a δ m k j * (3 * height a m k)^s) (piece a m k j l i) := by
    have hc : (M a n l i:ℝ) ≤ threshold a δ m k j := (Finset.mem_filter.mp hi).2.2.2
    let p : Block → Plane := fun w => (idx w * mesh n,j*height a m k)
    apply Wrap.mono (S:=piece a m k j l i) (T:=piece a m k j l i)
      (c:=(M a n l i:ℝ)*(3*height a m k)^s) _ (Subset.refl _) (mul_le_mul_of_nonneg_right hc (by positivity))
    apply Wrap.squares (fiber a n l i) p _ (by positivity) hr
    apply iUnion₂_mono
    intro w _
    apply Set.prod_mono
    · exact Icc_subset_Icc le_rfl (add_le_add_right hh _)
    · apply Icc_subset_Icc le_rfl
      dsimp [p]
      linarith
  apply (Wrap.uniformly _ _ hu).mono (Subset.refl _)
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast neighbors_le ha δ m k j l)
  unfold threshold
  positivity

lemma cover_layer (ha : 1/2<a) (ha1 : a<1) (hk : k≤m) (hm : 0<m)
    (hr : 3 * height a m k ≤ r) :
    Wrap s r (((m:ℝ)+1)*5*(3*height a m k)^s *
      exp (δ*Y a m k) * pressure a m k) (layer a δ m k) := by
  have hc (j : ℕ) (_ : j ∈ rows a m k) :=
    Wrap.uniformly (Finset.range (m+1)) (cross a δ m k j)
      (fun l _ => cover_cross (s:=s) (δ:=δ) ha ha1 hk hm hr j l)
  apply (Wrap.many _ _ _ hc).mono (Subset.refl _)
  simp only [Finset.card_range,Nat.cast_add,Nat.cast_one,pressure,threshold]
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

lemma cover_flat (a s : ℝ) (m : ℕ) (hr : mesh m ≤ r) :
    Wrap s r ((3:ℝ)^m * mesh m^s) (flat a m) := by
  simpa only [card_words,Nat.cast_pow,Nat.cast_ofNat] using
    (Wrap.squares (s:=s) (S:=flat a m) (words m) (fun w => (idx w * mesh m,low a w))
      (mesh m) (mesh_pos _).le hr (Subset.refl _))

end
end Okamoto
