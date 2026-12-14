import Okamoto.Grid
namespace Okamoto.Golden
noncomputable section

variable {F : ℝ → ℝ} {g p q R : ℝ}

lemma clip_unit (h : Cumulative F) : clip F 0 1 = F := by
  funext t
  unfold clip
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht,min_eq_left zero_le_one,h.left le_rfl,h.left ht]
  rw [max_eq_left ht]
  rcases le_total t 1 with hl|hl
  · rw [min_eq_left hl]
  · rw [min_eq_right hl,h.right hl,h.right le_rfl]

lemma point_append (g : ℝ) (u v : Word) (t : ℝ) :
    point g (u++v) t = point g u (point g v t) := by
  induction u with
  | nil => rfl
  | cons i u ih => cases i <;> simp [point,ih]

variable (h : Parameters g p q)
include h
lemma width_pos (w : Word) : 0 < width g w := by
  rw [width_eq]
  have hg := h.pos
  induction w with
  | nil => exact zero_lt_one
  | cons i w ih => cases i <;> simp only [len] <;> positivity

lemma grid_tree (hr : 0<R) (hf : Monotone F) (s : Finset ℕ) (n : ℕ) (w : Word)
    (hw : R ≤ width g w * g^(2*n)) :
    affinitySum s R (clip F (point g w 0) (point g w 1)) ≤
      3 * total (affinity (heightMass g F) (width g)) n w := by
  induction n generalizing w with
  | zero =>
    simp only [mul_zero,pow_zero,mul_one] at hw
    exact affinity_local hf hr hw s
  | succ n ih =>
    have hg := h.pos
    have le := (width_pos h w).le
    have hi : g^2 ≤ g := by nlinarith [h.hi]
    have e1 : point g (w++[false]) 0 = point g w 0 := by simp [point_append,point,A]
    have e2 : point g (w++[false]) 1 = point g w g := by simp [point_append,point,A]
    have e3 : point g (w++[true]) 0 = point g w g := by simp [point_append,point,B]
    have e4 : point g (w++[true]) 1 = point g w 1 := by
      simp [point_append,point,B,show g+g^2=1 by linarith [h.eq]]
    have wc : width g (w++[false]) = width g w * g := by
      simp only [width,e1,e2,point_len]
      ring
    have wd : width g (w++[true]) = width g w * g^2 := by
      simp only [width,e3,e4,point_len]
      rw [show 1-g=g^2 by linarith [h.eq]]
      ring
    rw [Nat.mul_succ,pow_add,mul_comm (g^(2*n)),← mul_assoc] at hw
    have h1 := ih (w++[false]) (by
      rw [wc]
      exact hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi le) (by positivity)))
    have h2 := ih (w++[true]) (by rw [wd]; exact hw)
    have h3 := width_pos h (w++[false])
    have h4 := width_pos h (w++[true])
    rw [width,e1,e2] at h3
    rw [width,e3,e4] at h4
    rw [e1,e2] at h1
    rw [e3,e4] at h2
    rw [total,mul_add]
    exact (affinity_split hf hr (sub_nonneg.mp h3.le) (sub_nonneg.mp h4.le) s).trans
      (add_le_add h1 h2)

variable (f : FixedLaw g p q F)
include f
theorem grid_decay (s : Finset ℕ) (l : ℕ) (hr : 0<R) (hr' : R ≤ g^(10*l)) :
    affinitySum s R F ≤ 3 * (1-g^9/128)^l := by
  have he := grid_tree h hr f.mono s (5*l) [] (by
    simp only [width,point,sub_zero,one_mul,show 2*(5*l) = 10*l by omega]
    exact hr')
  rw [point,point,clip_unit f.toCumulative] at he
  exact he.trans (mul_le_mul_of_nonneg_left (height_decay h f l).1 (by norm_num))

omit f in
lemma height_golden (n k : ℕ) (hk : k≤n) : height g n k = g^(n+2*k) := by
  rw [height,← h.cube,← pow_mul,← pow_add,show n-k+3*k=n+2*k by omega]

/-- Every occupied row is controlled using its actual integer multiplicity. -/
theorem row_affinity (n k : ℕ) (hk : k≤n) :
    (∑ j ∈ rows g n k, Real.sqrt ((M g n k j:ℝ) * height g n k / (4*g-1)^n) *
      Real.sqrt (height g n k)) ≤ 3*(1-g^9/128)^((n+2*k)/10) := by
  have hr := height_pos h.half n k
  have hl : height g n k ≤ g^(10*((n+2*k)/10)) := by
    rw [height_golden h n k hk]
    exact pow_le_pow_of_le_one h.pos.le h.hi (by omega)
  apply le_trans _ (grid_decay h f (rows g n k) _ hr hl)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ (pow_pos h.Zpos _),mul_comm (inc F (height g n k) i)]
  exact row_mass h f n k i

omit f h in
theorem golden_row_affinity {g : ℝ} (hg : 0<g) (he : g^2+g=1)
    (n k : ℕ) (hk : k≤n) :
    (∑ j ∈ rows g n k, Real.sqrt ((M g n k j:ℝ) * height g n k / (4*g-1)^n) *
      Real.sqrt (height g n k)) ≤ 3*(1-g^9/128)^((n+2*k)/10) := by
  have par : Parameters g (g/(4*g-1)) (1-2*(g/(4*g-1))) := ⟨hg,he,rfl,rfl⟩
  obtain ⟨G,fG⟩ := exists_symmetric par
  exact row_affinity par fG n k hk
end
end Okamoto.Golden
