import Okamoto.Carpet3
/-!
# Theorem 2: cells and the finite exponents

For a type `c`: sides `lx c = |c_x|`, `ly c = |c_y|`; short side `r = e^{-X}` and long side
`R = e^{-Y}`; the fast axis is `x` when `lx ≤ ly`.  A word of type `c` has the cell
`(⌊fast min / r⌋, ⌊slow min / R⌋)`.  `N_j` counts the distinct fast indices in row `j`,
`Z = Σ_j N_j^{Y/X}`, and `P_n = max_c log Z / Y`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : PSys ι)

namespace PSys

/-- The smallest modulus of an entry. -/
def rmin : ℝ := ⨅ i, min |(S.F i).cx| |(S.F i).cy|

lemma rmin_le (i : ι) : S.rmin ≤ min |(S.F i).cx| |(S.F i).cy| :=
  ciInf_le (Set.finite_range _).bddBelow i

variable [Nonempty ι]

lemma rmin_pos : 0 < S.rmin := by
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => min |(S.F i).cx| |(S.F i).cy|
  exact (lt_min (S.cx_pos j) (S.cy_pos j)).trans_le (le_ciInf hj)

lemma sides_ge (w : List ι) : S.rmin ^ w.length ≤ |(S.wmap w).cx| ∧
    S.rmin ^ w.length ≤ |(S.wmap w).cy| := by
  induction w with
  | nil => simp [idm]
  | cons i w ih =>
    rw [wmap_cons, comp_cx_abs, comp_cy_abs, List.length_cons, pow_succ']
    have h1 := min_le_left |(S.F i).cx| |(S.F i).cy|
    have h2 := min_le_right |(S.F i).cx| |(S.F i).cy|
    have hr := S.rmin_le i
    have h0 := S.rmin_pos.le
    constructor <;> split_ifs <;>
      exact mul_le_mul (by linarith) (by linarith [ih.1, ih.2]) (pow_nonneg h0 _) (abs_nonneg _)

/-- Sides of a type. -/
def lx (c : ι × Bool → ℕ) : ℝ := |S.cxOf c|
def ly (c : ι × Bool → ℕ) : ℝ := |S.cyOf c|

lemma lx_tvec (w : List ι) : S.lx (S.tvec w) = |(S.wmap w).cx| := by rw [lx, (S.wmap_lin w).1]
lemma ly_tvec (w : List ι) : S.ly (S.tvec w) = |(S.wmap w).cy| := by rw [ly, (S.wmap_lin w).2]

/-- Short and long sides. -/
def rs (c : ι × Bool → ℕ) : ℝ := min (S.lx c) (S.ly c)
def Rs (c : ι × Bool → ℕ) : ℝ := max (S.lx c) (S.ly c)

/-- Fast and slow exponents. -/
def Xe (c : ι × Bool → ℕ) : ℝ := -log (S.rs c)
def Ye (c : ι × Bool → ℕ) : ℝ := -log (S.Rs c)

/-- The fast axis is `x` when `lx ≤ ly`. -/
def fastX (c : ι × Bool → ℕ) : Bool := decide (S.lx c ≤ S.ly c)

/-- Fast and slow coordinates of a point. -/
def fastP (c : ι × Bool → ℕ) (p : Plane) : ℝ := if S.fastX c then p.1 else p.2
def slowP (c : ι × Bool → ℕ) (p : Plane) : ℝ := if S.fastX c then p.2 else p.1

/-- Fast and slow minima of the rectangle of a word. -/
def fmin (w : List ι) : ℝ := if S.fastX (S.tvec w) then (S.wmap w).xlo else (S.wmap w).ylo
def smin (w : List ι) : ℝ := if S.fastX (S.tvec w) then (S.wmap w).ylo else (S.wmap w).xlo

/-- The cell of a word. -/
def icell (w : List ι) : ℕ := ⌊S.fmin w / S.rs (S.tvec w)⌋₊
def jcell (w : List ι) : ℕ := ⌊S.smin w / S.Rs (S.tvec w)⌋₊

/-- Words of a type. -/
def Wt (c : ι × Bool → ℕ) (n : ℕ) : Finset (List ι) := (iwords n).filter fun w => S.tvec w = c

/-- Occupied rows. -/
def rowsT (c : ι × Bool → ℕ) (n : ℕ) : Finset ℕ := (S.Wt c n).image S.jcell

/-- Distinct occupied fast indices in a row. -/
def colsT (c : ι × Bool → ℕ) (n j : ℕ) : Finset ℕ :=
  ((S.Wt c n).filter fun w => S.jcell w = j).image S.icell

def Zt (c : ι × Bool → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ S.rowsT c n, ((S.colsT c n j).card : ℝ) ^ (S.Ye c / S.Xe c)

def Pt (c : ι × Bool → ℕ) (n : ℕ) : ℝ := log (S.Zt c n) / S.Ye c

/-- **The finite exponents.** -/
def Pn (n : ℕ) : ℝ := (S.tys n).sup' (S.tys_nonempty n) fun c => S.Pt c n

lemma Pt_le_Pn {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : S.Pt c n ≤ S.Pn n :=
  Finset.le_sup' (fun c => S.Pt c n) hc

lemma exists_Pn (n : ℕ) : ∃ c ∈ S.tys n, S.Pn n = S.Pt c n :=
  Finset.exists_mem_eq_sup' (S.tys_nonempty n) _

/-! ### Elementary bounds -/

lemma mem_tys {n : ℕ} {c : ι × Bool → ℕ} : c ∈ S.tys n ↔ ∃ w, w.length = n ∧ S.tvec w = c := by
  simp [tys, mem_iwords]

lemma sides_tys {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) :
    S.rmin ^ n ≤ S.lx c ∧ S.lx c ≤ S.rmax ^ n ∧ S.rmin ^ n ≤ S.ly c ∧ S.ly c ≤ S.rmax ^ n := by
  obtain ⟨w, rfl, rfl⟩ := (S.mem_tys).mp hc
  rw [lx_tvec, ly_tvec]
  exact ⟨(S.sides_ge w).1, (S.sides_le w).1, (S.sides_ge w).2, (S.sides_le w).2⟩

lemma rs_pos {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : 0 < S.rs c := by
  have := S.sides_tys hc
  have h0 := pow_pos S.rmin_pos n
  exact lt_min (by linarith) (by linarith)

lemma rs_le_Rs (c : ι × Bool → ℕ) : S.rs c ≤ S.Rs c := min_le_max

lemma Rs_le {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : S.Rs c ≤ S.rmax ^ n :=
  max_le (S.sides_tys hc).2.1 (S.sides_tys hc).2.2.2

lemma rs_ge {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : S.rmin ^ n ≤ S.rs c :=
  le_min (S.sides_tys hc).1 (S.sides_tys hc).2.2.1

/-- Logarithmic rates of the entries. -/
def alp : ℝ := -log S.rmax
def bet : ℝ := -log S.rmin

lemma rmin_le_rmax : S.rmin ≤ S.rmax := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (S.rmin_le i).trans ((min_le_max).trans (S.le_rmax i))

lemma rmax_pos : 0 < S.rmax := S.rmin_pos.trans_le S.rmin_le_rmax

lemma alp_pos : 0 < S.alp := neg_pos.mpr (log_neg S.rmax_pos S.rmax_lt_one)

lemma alp_le_bet : S.alp ≤ S.bet :=
  neg_le_neg (log_le_log S.rmin_pos S.rmin_le_rmax)

lemma Ye_ge {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : n * S.alp ≤ S.Ye c := by
  have h := log_le_log (S.rs_pos hc |>.trans_le (S.rs_le_Rs c)) (S.Rs_le hc)
  rw [log_pow] at h; unfold Ye alp; linarith

lemma Xe_le {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : S.Xe c ≤ n * S.bet := by
  have h := log_le_log (pow_pos S.rmin_pos n) (S.rs_ge hc)
  rw [log_pow] at h; unfold Xe bet; linarith

lemma Ye_le_Xe {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : S.Ye c ≤ S.Xe c :=
  neg_le_neg (log_le_log (S.rs_pos hc) (S.rs_le_Rs c))

lemma Ye_pos {n : ℕ} (hn : 0 < n) {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : 0 < S.Ye c :=
  lt_of_lt_of_le (mul_pos (by exact_mod_cast hn) S.alp_pos) (S.Ye_ge hc)

lemma Xe_pos {n : ℕ} (hn : 0 < n) {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : 0 < S.Xe c :=
  (S.Ye_pos hn hc).trans_le (S.Ye_le_Xe hc)

lemma theta_mem {n : ℕ} (hn : 0 < n) {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) :
    0 < S.Ye c / S.Xe c ∧ S.Ye c / S.Xe c ≤ 1 :=
  ⟨div_pos (S.Ye_pos hn hc) (S.Xe_pos hn hc), (div_le_one (S.Xe_pos hn hc)).mpr (S.Ye_le_Xe hc)⟩

lemma rowsT_nonempty {n : ℕ} {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : (S.rowsT c n).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := (S.mem_tys).mp hc
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_iwords.mpr hw, rfl⟩)⟩

lemma colsT_nonempty {n j : ℕ} {c : ι × Bool → ℕ} (hj : j ∈ S.rowsT c n) :
    (S.colsT c n j).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, rfl⟩)⟩

lemma one_le_Zt {n : ℕ} (hn : 0 < n) {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : 1 ≤ S.Zt c n := by
  obtain ⟨j, hj⟩ := S.rowsT_nonempty hc
  have h1 : (1:ℝ) ≤ (S.colsT c n j).card := by
    exact_mod_cast Finset.card_pos.mpr (S.colsT_nonempty hj)
  calc (1:ℝ) ≤ ((S.colsT c n j).card : ℝ) ^ (S.Ye c / S.Xe c) :=
        one_le_rpow h1 (S.theta_mem hn hc).1.le
    _ ≤ S.Zt c n := Finset.single_le_sum (f := fun j => ((S.colsT c n j).card : ℝ) ^
          (S.Ye c / S.Xe c)) (fun j _ => by positivity) hj

lemma Pt_nonneg {n : ℕ} (hn : 0 < n) {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) : 0 ≤ S.Pt c n :=
  div_nonneg (log_nonneg (S.one_le_Zt hn hc)) (S.Ye_pos hn hc).le

/-- Points of the rectangle lie in the fast and slow intervals of the cell. -/
lemma rect_fast_slow {w : List ι} {p : Plane} (hp : p ∈ (S.wmap w).rect) :
    S.fastP (S.tvec w) p ∈ Icc (S.fmin w) (S.fmin w + S.rs (S.tvec w)) ∧
      S.slowP (S.tvec w) p ∈ Icc (S.smin w) (S.smin w + S.Rs (S.tvec w)) := by
  obtain ⟨hx, hy⟩ := hp
  unfold fastP slowP fmin smin rs Rs fastX
  rw [S.lx_tvec, S.ly_tvec]
  split_ifs with h
  · rw [min_eq_left (by simpa using h), max_eq_right (by simpa using h)]; exact ⟨hx, hy⟩
  · push Not at h
    rw [min_eq_right (by simp at h; linarith), max_eq_left (by simp at h; linarith)]
    exact ⟨hy, hx⟩

lemma fmin_nonneg (w : List ι) : 0 ≤ S.fmin w := by
  have h := S.rect_wmap_sub w
  have hm : ((S.wmap w).xlo, (S.wmap w).ylo) ∈ (S.wmap w).rect :=
    ⟨⟨le_rfl, by linarith [abs_nonneg (S.wmap w).cx]⟩, ⟨le_rfl, by linarith [abs_nonneg (S.wmap w).cy]⟩⟩
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := h hm
  unfold fmin; split_ifs <;> assumption

lemma smin_nonneg (w : List ι) : 0 ≤ S.smin w := by
  have h := S.rect_wmap_sub w
  have hm : ((S.wmap w).xlo, (S.wmap w).ylo) ∈ (S.wmap w).rect :=
    ⟨⟨le_rfl, by linarith [abs_nonneg (S.wmap w).cx]⟩, ⟨le_rfl, by linarith [abs_nonneg (S.wmap w).cy]⟩⟩
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := h hm
  unfold smin; split_ifs <;> assumption

end PSys
end Carpet
end
end Okamoto
