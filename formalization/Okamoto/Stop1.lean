import Okamoto.Transfer
import Okamoto.Affinity
/-!
# Theorem 10, upper certificate: stopping partitions by cost

`leavesL m` lists the words of the partition into the cells of `A` (cost one) and `B`
(cost two) stopped when the remaining cost `m` is used up; for `m = 18` there are `6765`
of them.  Grid affinities are bounded by affinities summed over iterated stopping
partitions, and one stopping generation multiplies the affinity of every cell by at most
`η` whenever the finite inequalities `C_i ≤ η` of the certificate hold.
-/
namespace Okamoto.Golden
noncomputable section
open Real

/-- The words of the stopping partition with remaining cost `m`. -/
def leavesL : ℕ → List Word
  | 0 => [[]]
  | 1 => [[false], [true]]
  | m + 2 => (leavesL (m + 1)).map (List.cons false) ++ (leavesL m).map (List.cons true)

/-- The sum of `f` over the stopping partition below `w`. -/
def totC (f : Word → ℝ) (m : ℕ) (w : Word) : ℝ := ((leavesL m).map fun v => f (w ++ v)).sum

lemma totC_zero (f : Word → ℝ) (w : Word) : totC f 0 w = f w := by simp [totC, leavesL]

lemma totC_one (f : Word → ℝ) (w : Word) : totC f 1 w = f (w ++ [false]) + f (w ++ [true]) := by
  simp [totC, leavesL]

lemma totC_succ_succ (f : Word → ℝ) (m : ℕ) (w : Word) :
    totC f (m + 2) w = totC f (m + 1) (w ++ [false]) + totC f m (w ++ [true]) := by
  simp only [totC, leavesL, List.map_append, List.map_map, List.sum_append]
  congr 2 <;> (apply List.map_congr_left; intro v _; simp)

lemma totC_nonneg {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) (m : ℕ) (w : Word) : 0 ≤ totC f m w :=
  List.sum_nonneg fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact hf _

lemma totC_mono {f f' : Word → ℝ} (h : ∀ w, f w ≤ f' w) (m : ℕ) (w : Word) :
    totC f m w ≤ totC f' m w := by
  unfold totC
  induction leavesL m with
  | nil => simp
  | cons v l ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (h _) ih

lemma totC_smul (f : Word → ℝ) (c : ℝ) (m : ℕ) (w : Word) :
    totC (fun v => c * f v) m w = c * totC f m w := by
  unfold totC
  induction leavesL m with
  | nil => simp
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- `L` successive stopping generations of cost `s`. -/
def totN (f : Word → ℝ) (s : ℕ) : ℕ → Word → ℝ
  | 0, w => f w
  | L + 1, w => totC (totN f s L) s w

theorem totN_le {f : Word → ℝ} {s : ℕ} {η : ℝ} (hη : 0 ≤ η) (hf : ∀ w, 0 ≤ f w)
    (hstep : ∀ w, totC f s w ≤ η * f w) (L : ℕ) (w : Word) : totN f s L w ≤ η ^ L * f w := by
  induction L generalizing w with
  | zero => simp [totN]
  | succ L ih =>
    calc totN f s (L + 1) w = totC (totN f s L) s w := rfl
      _ ≤ totC (fun v => η ^ L * f v) s w := totC_mono ih s w
      _ = η ^ L * totC f s w := totC_smul f _ s w
      _ ≤ η ^ L * (η * f w) := mul_le_mul_of_nonneg_left (hstep w) (pow_nonneg hη L)
      _ = η ^ (L + 1) * f w := by ring

/-! ### Grid affinities are bounded by stopping-tree affinities -/

section grid
variable {F : ℝ → ℝ} {g p q R : ℝ} (h : Parameters g p q)
include h

/-- The clipped distribution function of the cell of a word. -/
def clipAt (g : ℝ) (F : ℝ → ℝ) (w : Word) : ℝ → ℝ := clip F (point g w 0) (point g w 1)

omit h in
lemma point_false0 (w : Word) : point g (w ++ [false]) 0 = point g w 0 := by
  simp [point_append, point, A]
omit h in
lemma point_false1 (w : Word) : point g (w ++ [false]) 1 = point g w g := by
  simp [point_append, point, A]
omit h in
lemma point_true0 (w : Word) : point g (w ++ [true]) 0 = point g w g := by
  simp [point_append, point, B]

lemma point_true1 (w : Word) : point g (w ++ [true]) 1 = point g w 1 := by
  simp [point_append, point, B, show g + g ^ 2 = 1 by linarith [h.eq]]

lemma width_false (w : Word) : width g (w ++ [false]) = width g w * g := by
  simp only [width, point_false0, point_false1, point_len]; ring

lemma width_true (w : Word) : width g (w ++ [true]) = width g w * g ^ 2 := by
  simp only [width, point_true0, point_true1 h, point_len]
  rw [show 1 - g = g ^ 2 by linarith [h.eq]]; ring

lemma split_cell (hr : 0 < R) (hf : Monotone F) (s : Finset ℕ) (w : Word) :
    affinitySum s R (clipAt g F w) ≤
      affinitySum s R (clipAt g F (w ++ [false])) + affinitySum s R (clipAt g F (w ++ [true])) := by
  have h3 := width_pos h (w ++ [false])
  have h4 := width_pos h (w ++ [true])
  rw [width, point_false0, point_false1] at h3
  rw [width, point_true0, point_true1 h] at h4
  unfold clipAt
  rw [point_false0, point_false1, point_true0, point_true1 h]
  exact affinity_split hf hr (sub_nonneg.mp h3.le) (sub_nonneg.mp h4.le) s

/-- **One stopping generation in the grid.** -/
theorem grid_stop (hr : 0 < R) (hf : Monotone F) (s : Finset ℕ) (H : Word → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hH : ∀ v, R ≤ width g v * c → affinitySum s R (clipAt g F v) ≤ 3 * H v) :
    ∀ m w, R ≤ width g w * g ^ (m + 1) * c → affinitySum s R (clipAt g F w) ≤ 3 * totC H m w := by
  have hg := h.pos
  have hg1 : g ≤ 1 := h.hi
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hw
    have hwid := (width_pos h w).le
    rcases m with _ | _ | m
    · rw [totC_zero]
      refine hH w (hw.trans ?_)
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hwid hg1) hc
    · rw [totC_one, mul_add]
      refine (split_cell h hr hf s w).trans (add_le_add (hH _ ?_) (hH _ ?_))
      · rw [width_false h]
        refine hw.trans (mul_le_mul_of_nonneg_right ?_ hc)
        rw [show (0 + 1 + 1) = 2 from rfl]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hwid
      · rw [width_true h]; exact hw.trans_eq (by ring)
    · rw [totC_succ_succ, mul_add]
      refine (split_cell h hr hf s w).trans (add_le_add (ih (m + 1) (by omega) _ ?_)
        (ih m (by omega) _ ?_))
      · rw [width_false h]; exact hw.trans_eq (by ring)
      · rw [width_true h]; exact hw.trans_eq (by ring)

/-- **Iterated stopping generations in the grid.** -/
theorem grid_nested (hr : 0 < R) (hf : Monotone F) (s : Finset ℕ) (c : ℕ) (L : ℕ) :
    ∀ w, R ≤ width g w * g ^ ((c + 1) * L) →
      affinitySum s R (clipAt g F w) ≤ 3 * totN (affinity (heightMass g F) (width g)) c L w := by
  induction L with
  | zero =>
    intro w hw
    simp only [mul_zero, pow_zero, mul_one] at hw
    have := affinity_local hf hr hw s
    simpa [totN, clipAt, affinity, heightMass, width] using this
  | succ L ih =>
    intro w hw
    refine grid_stop h hr hf s _ (pow_nonneg h.pos.le _) (fun v hv => ih v hv) c w ?_
    rw [mul_assoc, ← pow_add]; convert hw using 3; ring

end grid

/-! ### Linear functionals of the seven coordinates -/

/-- The seven coordinates. -/
def cd (x : Col) : Fin 7 → ℝ := ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
  x.2.2.2.2.2.2]

/-- The unit columns. -/
def unitC (i : Fin 7) : Col := (if i = 0 then 1 else 0, if i = 1 then 1 else 0,
  if i = 2 then 1 else 0, if i = 3 then 1 else 0, if i = 4 then 1 else 0,
  if i = 5 then 1 else 0, if i = 6 then 1 else 0)

lemma digit_add (p q : ℝ) (d : Bool) (x y : Col) :
    applyDigit p q d (x + y) = applyDigit p q d x + applyDigit p q d y := by
  rcases x with ⟨a,b,c,e,f,g,h⟩
  rcases y with ⟨A,B,C,E,F,G,H⟩
  cases d <;> ext <;> simp [applyDigit, stepA, stepB] <;> ring

lemma digit_scale (p q : ℝ) (d : Bool) (x : Col) (t : ℝ) :
    applyDigit p q d (scale t x) = scale t (applyDigit p q d x) := by
  rcases x with ⟨a,b,c,e,f,g,h⟩
  cases d <;> ext <;> simp [applyDigit, stepA, stepB, scale] <;> ring

lemma act_add' (p q : ℝ) (w : Word) (x y : Col) :
    act p q w (x + y) = act p q w x + act p q w y := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [act, ih, digit_add]

lemma act_scale' (p q : ℝ) (w : Word) (x : Col) (t : ℝ) :
    act p q w (scale t x) = scale t (act p q w x) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [act, ih, digit_scale]

lemma act_append' (p q : ℝ) (w v : Word) (x : Col) : act p q (w ++ v) x = act p q w (act p q v x) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [List.cons_append, act, ih]

lemma col_decomp (x : Col) : x = ∑ i : Fin 7, scale (cd x i) (unitC i) := by
  rcases x with ⟨a,b,c,e,f,g,h⟩
  simp only [Fin.sum_univ_seven, cd, unitC, scale]
  ext <;> simp

lemma act_sum' (p q : ℝ) (w : Word) (x : Fin 7 → Col) :
    act p q w (∑ i, x i) = ∑ i, act p q w (x i) := by
  simp only [Fin.sum_univ_seven, act_add']

lemma fst_sum (x : Fin 7 → Col) : (∑ i, x i).1 = ∑ i, (x i).1 := by
  simp only [Fin.sum_univ_seven, Prod.fst_add]

/-- **The first coordinate of `act w` is a linear functional.** -/
lemma act_fst_linear (p q : ℝ) (w : Word) (x : Col) :
    (act p q w x).1 = ∑ i, cd x i * (act p q w (unitC i)).1 := by
  conv_lhs => rw [col_decomp x, act_sum', fst_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_scale']; simp [scale]

lemma digit_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (d : Bool) {x : Col} (hx : (0:Col) ≤ x) :
    (0:Col) ≤ applyDigit p q d x := by
  cases d
  · show (0:Col) ≤ stepA p q x
    have h0 : stepA p q 0 = 0 := by ext <;> simp [stepA]
    have := stepA_bound hp hq le_rfl le_rfl (le_refl (0:Col)) hx
    rw [h0] at this; exact this
  · exact (stepB_bound hp hq le_rfl le_rfl hx le_rfl).1

lemma act_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (w : Word) {x : Col} (hx : (0:Col) ≤ x) :
    (0:Col) ≤ act p q w x := by
  induction w with
  | nil => exact hx
  | cons d w ih => exact digit_nonneg hp hq d ih

lemma unitC_nonneg (i : Fin 7) : (0:Col) ≤ unitC i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [unitC] <;> split_ifs <;> norm_num

lemma cd_nonneg {x : Col} (hx : (0:Col) ≤ x) (i : Fin 7) : 0 ≤ cd x i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hx
  fin_cases i <;> simp [cd] <;> assumption

/-! ### One generation from the certificate -/

lemma sqrt_two_cs {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    √x * √y + √X * √Y ≤ √(x + X) * √(y + Y) := by
  rw [← sqrt_mul hx, ← sqrt_mul hX, ← sqrt_mul (add_nonneg hx hX)]
  apply le_sqrt_of_sq_le
  have h1 := sq_sqrt (mul_nonneg hx hy)
  have h2 := sq_sqrt (mul_nonneg hX hY)
  have h3 : √(x * y) * √(X * Y) = √(x * Y) * √(X * y) := by
    rw [← sqrt_mul (mul_nonneg hx hy), ← sqrt_mul (mul_nonneg hx hY)]; ring_nf
  have h4 := sq_sqrt (mul_nonneg hx hY)
  have h5 := sq_sqrt (mul_nonneg hX hy)
  nlinarith [sq_nonneg (√(x * Y) - √(X * y)), sqrt_nonneg (x * y), sqrt_nonneg (X * Y)]

/-- Cauchy–Schwarz for list sums of square roots. -/
lemma list_cs {α : Type*} (l : List α) (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    (l.map fun a => √(f a) * √(g a)).sum ≤ √((l.map f).sum) * √((l.map g).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hF : 0 ≤ (l.map f).sum := List.sum_nonneg fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact hf b
    have hG : 0 ≤ (l.map g).sum := List.sum_nonneg fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact hg b
    exact (add_le_add_right ih _ |>.trans_eq' rfl).trans
      (sqrt_two_cs (hf a) (hg a) hF hG) |>.trans' (by linarith [ih])

lemma list_sum_fin7 {α : Type*} (l : List α) (f : α → Fin 7 → ℝ) :
    (l.map fun a => ∑ i, f a i).sum = ∑ i, (l.map fun a => f a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_sum_mul {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma leaves_act_sum {p q : ℝ} (hp : 0 ≤ p) (hpq : q = 1 - 2 * p) (m : ℕ) :
    ((leavesL m).map fun v => act p q v (column p)).sum = column p := by
  have hsplit : stepA p q (column p) + stepB p q (column p) = column p := by
    have hn : 1 + p ≠ 0 := by linarith
    subst hpq
    ext <;> simp [stepA, stepB, column] <;> field_simp <;> ring
  -- a stronger statement for every column of the form `act u (column p)`-sums
  suffices H : ∀ m, ∀ x : Col, stepA p q x + stepB p q x = x →
      ((leavesL m).map fun v => act p q v x).sum = x by
    exact H m _ hsplit
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    rcases m with _ | _ | m
    · simp [leavesL, act]
    · simp [leavesL, act, applyDigit, hx]
    · simp only [leavesL, List.map_append, List.map_map, List.sum_append]
      have e1 : ((leavesL (m + 1)).map ((fun v => act p q v x) ∘ List.cons false)) =
          (leavesL (m + 1)).map (fun v => stepA p q (act p q v x)) := by
        congr 1
      have e2 : ((leavesL m).map ((fun v => act p q v x) ∘ List.cons true)) =
          (leavesL m).map (fun v => stepB p q (act p q v x)) := by
        congr 1
      rw [e1, e2]
      have hA : ((leavesL (m + 1)).map (fun v => stepA p q (act p q v x))).sum =
          stepA p q ((leavesL (m + 1)).map fun v => act p q v x).sum := by
        induction leavesL (m + 1) with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          try exact (by ext <;> simp [stepA] : stepA p q 0 = 0).symm
        | cons v l ihl =>
          simp only [List.map_cons, List.sum_cons, ihl]
          have := digit_add p q false (act p q v x) ((l.map fun v => act p q v x).sum)
          simpa [applyDigit] using this.symm
      have hB : ((leavesL m).map (fun v => stepB p q (act p q v x))).sum =
          stepB p q ((leavesL m).map fun v => act p q v x).sum := by
        induction leavesL m with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          try exact (by ext <;> simp [stepB] : stepB p q 0 = 0).symm
        | cons v l ihl =>
          simp only [List.map_cons, List.sum_cons, ihl]
          have := digit_add p q true (act p q v x) ((l.map fun v => act p q v x).sum)
          simpa [applyDigit] using this.symm
      rw [hA, hB, ih (m + 1) (by omega) x hx, ih m (by omega) x hx, hx]

/-- The finite certificate of one stopping generation, with weights `u`. -/
structure StopCert (p q g : ℝ) (s : ℕ) (u : Fin 7 → ℝ) (η : ℝ) : Prop where
  u_nonneg : ∀ j, 0 ≤ u j
  u_sum : ∑ j, u j = 1
  col_pos : ∀ i, 0 < cd (column p) i
  R_pos : ∀ v ∈ leavesL s, 0 < ∑ j, u j * (cd (act p q v (column p)) j / cd (column p) j)
  C_le : ∀ i, ((leavesL s).map fun v =>
    cd (act p q v (column p)) i / cd (column p) i *
      √(len g v / ∑ j, u j * (cd (act p q v (column p)) j / cd (column p) j))).sum ≤ η

lemma len_append' (g : ℝ) (w v : Word) : len g (w ++ v) = len g w * len g v := by
  induction w with
  | nil => simp [len]
  | cons d w ih => cases d <;> simp [len, ih, mul_assoc]

lemma len_pos {g : ℝ} (hg : 0 < g) (w : Word) : 0 < len g w := by
  induction w with
  | nil => simp [len]
  | cons d w ih => cases d <;> simp only [len] <;> positivity

/-- **One stopping generation.** The certificate bounds the affinity of every cell after one
generation by `η` times its affinity. -/
theorem stop_step {p q g : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 1 - 2 * p) (hg : 0 < g)
    {s : ℕ} {u : Fin 7 → ℝ} {η : ℝ} (hη : 0 ≤ η) (C : StopCert p q g s u η) (w : Word) :
    totC (affinity (mass p q) (len g)) s w ≤ η * affinity (mass p q) (len g) w := by
  set col := column p with hcoldef
  have hcol : ∀ i, cd col i ≠ 0 := fun i => (C.col_pos i).ne'
  set c : Fin 7 → ℝ := fun i => (act p q w (unitC i)).1 with hcdef
  have hc : ∀ i, 0 ≤ c i := fun i => (act_nonneg hp hq w (unitC_nonneg i)).1
  set α : Fin 7 → ℝ := fun i => c i * cd col i
  have hα : ∀ i, 0 ≤ α i := fun i => mul_nonneg (hc i) (C.col_pos i).le
  set Y : Word → Fin 7 → ℝ := fun v i => cd (act p q v col) i / cd col i
  have hY : ∀ v i, 0 ≤ Y v i := fun v i =>
    div_nonneg (cd_nonneg (act_nonneg hp hq v (show (0:Col) ≤ col from
      ⟨zero_le_one, zero_le_one, (C.col_pos 2).le, (C.col_pos 3).le, zero_le_one,
        (C.col_pos 5).le, zero_le_one⟩)) i) (C.col_pos i).le
  set Rv : Word → ℝ := fun v => ∑ j, u j * Y v j
  set a : Word → ℝ := fun v => ∑ i, α i * Y v i
  have ha : ∀ v, 0 ≤ a v := fun v => Finset.sum_nonneg fun i _ => mul_nonneg (hα i) (hY v i)
  -- masses of extensions
  have hmass : ∀ v, mass p q (w ++ v) = a v := by
    intro v
    simp only [mass, act_append', a, α, Y]
    rw [act_fst_linear p q w (act p q v col)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hcol i
    rw [hcdef]; field_simp
  have hmw : mass p q w = ∑ i, α i := by
    simp only [mass, α]
    rw [act_fst_linear p q w col]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hlen := len_pos hg
  -- rewrite the generation sum
  have hgen : totC (affinity (mass p q) (len g)) s w =
      √(len g w) * ((leavesL s).map fun v => √(a v * √(len g v / Rv v)) *
        √(Rv v * √(len g v / Rv v))).sum := by
    unfold totC
    rw [← list_sum_mul]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    have hR : 0 < Rv v := C.R_pos v hv
    have hR' : Rv v ≠ 0 := hR.ne'
    have hl := hlen v
    simp only [affinity, hmass, len_append']
    rw [← sqrt_mul (mul_nonneg (ha v) (sqrt_nonneg _))]
    have : a v * √(len g v / Rv v) * (Rv v * √(len g v / Rv v)) = a v * len g v := by
      have h2 := sq_sqrt (div_nonneg hl.le hR.le)
      calc a v * √(len g v / Rv v) * (Rv v * √(len g v / Rv v))
          = a v * Rv v * (√(len g v / Rv v)) ^ 2 := by ring
        _ = a v * len g v := by rw [h2]; field_simp
    rw [this, sqrt_mul (ha v), sqrt_mul (hlen w).le]; ring
  rw [hgen]
  have hcs := list_cs (leavesL s) (fun v => a v * √(len g v / Rv v)) (fun v => Rv v * √(len g v / Rv v))
    (fun v => mul_nonneg (ha v) (sqrt_nonneg _))
    (fun v => mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (C.u_nonneg j) (hY v j))
      (sqrt_nonneg _))
  have hX : ((leavesL s).map fun v => a v * √(len g v / Rv v)).sum ≤ η * ∑ i, α i := by
    have e : ((leavesL s).map fun v => a v * √(len g v / Rv v)).sum =
        ∑ i, α i * ((leavesL s).map fun v => Y v i * √(len g v / Rv v)).sum := by
      calc ((leavesL s).map fun v => a v * √(len g v / Rv v)).sum
          = ((leavesL s).map fun v => ∑ i, α i * (Y v i * √(len g v / Rv v))).sum := by
            congr 1; refine List.map_congr_left fun v _ => ?_
            simp only [a, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, ((leavesL s).map fun v => α i * (Y v i * √(len g v / Rv v))).sum :=
            list_sum_fin7 (leavesL s) (fun v i => α i * (Y v i * √(len g v / Rv v)))
        _ = _ := Finset.sum_congr rfl fun i _ => list_sum_mul _ _ _
    rw [e]
    calc ∑ i, α i * ((leavesL s).map fun v => Y v i * √(len g v / Rv v)).sum
        ≤ ∑ i, α i * η := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (C.C_le i) (hα i)
      _ = η * ∑ i, α i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hY' : ((leavesL s).map fun v => Rv v * √(len g v / Rv v)).sum ≤ η := by
    have e : ((leavesL s).map fun v => Rv v * √(len g v / Rv v)).sum =
        ∑ j, u j * ((leavesL s).map fun v => Y v j * √(len g v / Rv v)).sum := by
      calc ((leavesL s).map fun v => Rv v * √(len g v / Rv v)).sum
          = ((leavesL s).map fun v => ∑ j, u j * (Y v j * √(len g v / Rv v))).sum := by
            congr 1; refine List.map_congr_left fun v _ => ?_
            simp only [Rv, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, ((leavesL s).map fun v => u j * (Y v j * √(len g v / Rv v))).sum :=
            list_sum_fin7 (leavesL s) (fun v j => u j * (Y v j * √(len g v / Rv v)))
        _ = _ := Finset.sum_congr rfl fun j _ => list_sum_mul _ _ _
    rw [e]
    calc ∑ j, u j * ((leavesL s).map fun v => Y v j * √(len g v / Rv v)).sum
        ≤ ∑ j, u j * η := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (C.C_le j) (C.u_nonneg j)
      _ = η := by rw [← Finset.sum_mul, C.u_sum, one_mul]
  have hα0 : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => hα i
  calc √(len g w) * ((leavesL s).map fun v => √(a v * √(len g v / Rv v)) *
        √(Rv v * √(len g v / Rv v))).sum
      ≤ √(len g w) * (√(η * ∑ i, α i) * √η) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sqrt_nonneg _)
        exact mul_le_mul (sqrt_le_sqrt hX) (sqrt_le_sqrt hY') (sqrt_nonneg _) (sqrt_nonneg _)
    _ = η * affinity (mass p q) (len g) w := by
        rw [affinity, hmw, sqrt_mul hη]
        have hηη : √η * √η = η := mul_self_sqrt hη
        linear_combination (√(len g w) * √(∑ i, α i)) * hηη

end
end Okamoto.Golden
