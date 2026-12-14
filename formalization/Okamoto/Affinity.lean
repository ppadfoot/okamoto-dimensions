import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Okamoto.Golden
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- The weights u encode a nonnegative row of a matrix product normalised to
   put total mass one on the seven-measure column. -/
namespace Okamoto.Golden
open Finset
noncomputable section

def evalCol (u x : Col) : ℝ :=
  let (a,b,c,d,e,f,h) := u
  let (r,s,t,v,w,y,z) := x
  a*r + b*s + c*t + d*v + e*w + f*y + h*z

theorem evalCol_mono {u x y : Col} (hu : (0 : Col) ≤ u) (h : x ≤ y) :
    evalCol u x ≤ evalCol u y := by
  rcases u with ⟨a,b,c,d,e,f,g⟩
  rcases x with ⟨r,s,t,v,w,i,j⟩
  rcases y with ⟨R,S,T,V,W,I,J⟩
  rcases hu with ⟨ha,hb,hc,hd,he,hf,hg⟩
  rcases h with ⟨hr,hs,ht,hv,hw,hi,hj⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hr ha) (mul_le_mul_of_nonneg_left hs hb))
    (mul_le_mul_of_nonneg_left ht hc)) (mul_le_mul_of_nonneg_left hv hd))
    (mul_le_mul_of_nonneg_left hw he)) (mul_le_mul_of_nonneg_left hi hf))
    (mul_le_mul_of_nonneg_left hj hg)

theorem evalCol_scale (u x : Col) (t : ℝ) :
    evalCol u (scale t x) = t * evalCol u x := by
  rcases u with ⟨a,b,c,d,e,f,g⟩
  rcases x with ⟨r,s,h,v,w,i,j⟩
  simp only [scale, evalCol]
  ring

/-- The probability of the ABBBB cell for any normalized nonnegative row. -/
theorem conditional_witness {g p q : ℝ} (hg : 0 < g) (eq : g^2 + g = 1)
    (ep : p = g / (4*g-1)) (eq' : q = 1-2*p)
    {u : Col} (hu : (0 : Col) ≤ u) (hm : evalCol u (column p) = 1) :
    evalCol u (run p q (column p)) ≤ 3/4*g^9 := by
  have h := evalCol_mono hu (matrix_witness hg eq ep eq')
  rw [evalCol_scale, hm, mul_one] at h
  exact h

/-- The entries of a and b are square roots of the two partition laws. -/
theorem one_cell_gap {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∑ i ∈ s, (a i)^2 = 1) (hb : ∑ i ∈ s, (b i)^2 = 1)
    {j : ι} (hj : j ∈ s) (h : 4*(a j)^2 ≤ 3*(b j)^2) :
    ∑ i ∈ s, a i * b i ≤ 1 - (b j)^2 / 128 := by
  have single : (a j - b j)^2 ≤ ∑ i ∈ s, (a i - b i)^2 :=
    Finset.single_le_sum (f := fun i => (a i - b i)^2)
      (fun i _ => sq_nonneg _) hj
  have part : (b j)^2 ≤ 64*(a j - b j)^2 := by
    nlinarith only [h, sq_nonneg (8*a j - 7*b j), sq_nonneg (b j)]
  have sumid : (∑ i ∈ s, (a i - b i)^2) =
      (∑ i ∈ s, (a i)^2) - 2*(∑ i ∈ s, a i * b i) + (∑ i ∈ s, (b i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

theorem golden_affinity_gap {g p q : ℝ} (hg : 0 < g) (eq : g^2 + g = 1)
    (ep : p = g / (4*g-1)) (eq' : q = 1-2*p)
    {u : Col} (hu : (0 : Col) ≤ u) (hm : evalCol u (column p) = 1)
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∑ i ∈ s, (a i)^2 = 1) (hb : ∑ i ∈ s, (b i)^2 = 1)
    {j : ι} (hj : j ∈ s)
    (hjA : (a j)^2 = evalCol u (run p q (column p)))
    (hjB : (b j)^2 = g^9) :
    (∑ i ∈ s, a i * b i) ≤ 1 - g^9 / 128 ∧ 1 - g^9 / 128 < 1 := by
  have h := conditional_witness hg eq ep eq' hu hm
  have w : 4*(a j)^2 ≤ 3*(b j)^2 := by rw [hjA, hjB]; linarith
  have gap := one_cell_gap s a b ha hb hj w
  rw [hjB] at gap
  exact ⟨gap, sub_lt_self _ (by positivity)⟩

end
end Okamoto.Golden
