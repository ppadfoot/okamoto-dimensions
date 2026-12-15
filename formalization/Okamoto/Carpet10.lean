import Okamoto.Carpet9
/-!
# Theorem 2: concatenating selected blocks

Words `W(x) = ws(x₀) ⋯ ws(x_{h-1}) s` built from the blocks of a selected subsystem and a fixed
suffix all have one type.  At the first differing block their rectangles are separated along the
slow coordinate (different rows) or the fast coordinate (one row) by at least twice the
corresponding final side, so they occupy distinct cells.  Along the final slow axis at most `L^h`
of them share a row when the final fast axis is the fast axis of the blocks.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

/-- A lower bound for sums of `θ`-th powers of counts below a cap. -/
lemma sum_rpow_ge {α : Type*} (s : Finset α) (m : α → ℕ) {K θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK : ∀ j ∈ s, (m j : ℝ) ≤ K) :
    (∑ j ∈ s, (m j : ℝ)) * K ^ (θ - 1) ≤ ∑ j ∈ s, (m j : ℝ) ^ θ := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Nat.eq_zero_or_pos (m j) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul, zero_rpow hθ0.ne']
  · have hm : (0:ℝ) < m j := by exact_mod_cast hpos
    calc (m j : ℝ) * K ^ (θ - 1) ≤ (m j : ℝ) * (m j : ℝ) ^ (θ - 1) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hm (hK j hj) (by linarith)) hm.le
      _ = (m j : ℝ) ^ θ := by
          rw [← rpow_one_add' hm.le (by linarith)]; congr 1; ring

/-- Codes extending a finite choice. -/
def extc {B L h : ℕ} [NeZero B] [NeZero L] (x : Fin h → Fin B × Fin L) : ℕ → Fin B × Fin L :=
  fun k => if hk : k < h then x ⟨k, hk⟩ else default

lemma cw_extc {B L h : ℕ} [NeZero B] [NeZero L] (x : Fin h → Fin B × Fin L) :
    cw (extc x) h = List.ofFn x := by
  simp [cw, extc]

/-- The lower corner of the image rectangle. -/
def lo (g : PMap) : Plane := (g.xlo, g.ylo)

lemma lo_mem (g : PMap) : lo g ∈ g.rect := by
  show (g.xlo, g.ylo) ∈ g.rect
  exact ⟨⟨le_rfl, by linarith [abs_nonneg g.cx]⟩, ⟨le_rfl, by linarith [abs_nonneg g.cy]⟩⟩

lemma scl_comp_diag {g : PMap} (hg : g.sw = false) (f : PMap) (e : Bool) :
    scl e (comp g f) = scl e g * scl e f := by
  cases e <;> simp [scl, comp, hg]

lemma DSys.abs_scl {B L : ℕ} [NeZero B] [NeZero L] (T : DSys B L) (u : List (Fin B × Fin L)) :
    |scl T.b (T.wmap u)| = T.a1 ^ u.length ∧ |scl (!T.b) (T.wmap u)| = T.a2 ^ u.length := by
  obtain ⟨-, hcx, hcy⟩ := T.wmap_diag u
  unfold scl DSys.a1 DSys.a2; cases T.b <;> simp [hcx, hcy, abs_pow]

lemma DSys.a1_le_one {B L : ℕ} [NeZero B] [NeZero L] (T : DSys B L) : T.a1 ≤ 1 := T.a1_lt.le
lemma DSys.a2_le_one {B L : ℕ} [NeZero B] [NeZero L] (T : DSys B L) : T.a2 ≤ 1 := T.a2_lt.le

lemma first_diff {α : Type*} {h : ℕ} {x x' : Fin h → α} (hne : x ≠ x') :
    ∃ q : Fin h, (∀ k : Fin h, k < q → x k = x' k) ∧ x q ≠ x' q := by
  classical
  have hex : (Finset.univ.filter fun k => x k ≠ x' k).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  refine ⟨_, fun k hk => ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2⟩
  by_contra hk'
  exact absurd (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)) (not_le.mpr hk)

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)
variable {B L : ℕ} [NeZero B] [NeZero L]

/-- Concatenation of blocks. -/
def blk (ws : Fin B × Fin L → List ι) (u : List (Fin B × Fin L)) : List ι := u.flatMap ws

section blocks

variable (T : DSys B L) (ws : Fin B × Fin L → List ι) (hF : ∀ v, T.F v = S.wmap (ws v))
include hF

lemma wmap_blk (u : List (Fin B × Fin L)) : S.wmap (blk ws u) = T.wmap u := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    rw [blk, List.flatMap_cons, wmap_append, ← blk, ih, ← hF]; rfl

lemma tvec_blk (hty : ∀ v v', S.tvec (ws v) = S.tvec (ws v')) (v0 : Fin B × Fin L)
    (u : List (Fin B × Fin L)) : S.tvec (blk ws u) = u.length • S.tvec (ws v0) := by
  induction u with
  | nil => simp [blk, tvec]
  | cons v u ih =>
    rw [blk, List.flatMap_cons, tvec_append, ← blk, ih, ← hF, T.sw0, hty v v0]
    simp only [Bool.false_eq_true, if_false, List.length_cons, succ_nsmul, add_comm]

lemma len_blk {n' : ℕ} (hlen : ∀ v, (ws v).length = n') (u : List (Fin B × Fin L)) :
    (blk ws u).length = u.length * n' := by
  induction u with
  | nil => simp [blk]
  | cons v u ih => rw [blk, List.flatMap_cons, List.length_append, ← blk, ih, hlen]; simp; ring

end blocks

/-- **Counting occupied cells.** -/
lemma Zt_ge {α : Type*} [DecidableEq α] {N : ℕ} (hN : 1 ≤ N) {c : ι × Bool → ℕ} (hc : c ∈ S.tys N)
    (A : Finset α) (W : α → List ι) (hW : ∀ x ∈ A, W x ∈ S.Wt c N)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, S.icell (W x) = S.icell (W y) → S.jcell (W x) = S.jcell (W y) →
      x = y)
    {K : ℝ} (hK : ∀ j, ((A.filter fun x => S.jcell (W x) = j).card : ℝ) ≤ K) :
    (A.card : ℝ) * K ^ (S.Ye c / S.Xe c - 1) ≤ S.Zt c N := by
  classical
  obtain ⟨hθ0, hθ1⟩ := S.theta_mem hN hc
  set J := fun x => S.jcell (W x)
  set m : ℕ → ℕ := fun j => (A.filter fun x => J x = j).card
  have hsub : A.image J ⊆ S.rowsT c N := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image_of_mem _ (hW x hx)
  have hm : ∀ j, m j ≤ (S.colsT c N j).card := by
    intro j
    have hinjI : Set.InjOn (fun x => S.icell (W x)) (A.filter fun x => J x = j : Set α) := by
      intro x hx y hy he
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      exact hinj x hx'.1 y hy'.1 he (hx'.2.trans hy'.2.symm)
    show (A.filter fun x => J x = j).card ≤ _
    rw [← Finset.card_image_of_injOn hinjI]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨W x, Finset.mem_filter.mpr ⟨hW x hx'.1, hx'.2⟩, rfl⟩
  have hcount : (A.card : ℝ) = ∑ j ∈ A.image J, (m j : ℝ) := by
    rw [Finset.card_eq_sum_card_image J A]; push_cast; rfl
  calc (A.card : ℝ) * K ^ (S.Ye c / S.Xe c - 1)
      = (∑ j ∈ A.image J, (m j : ℝ)) * K ^ (S.Ye c / S.Xe c - 1) := by rw [hcount]
    _ ≤ ∑ j ∈ A.image J, (m j : ℝ) ^ (S.Ye c / S.Xe c) :=
        sum_rpow_ge _ m hθ0 hθ1 fun j _ => hK j
    _ ≤ ∑ j ∈ A.image J, ((S.colsT c N j).card : ℝ) ^ (S.Ye c / S.Xe c) :=
        Finset.sum_le_sum fun j _ => rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast hm j) hθ0.le
    _ ≤ S.Zt c N := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity

/-- The side of a type along a coordinate. -/
def sideAlong (e : Bool) (c : ι × Bool → ℕ) : ℝ := if e then S.lx c else S.ly c

lemma sideAlong_tvec (e : Bool) (w : List ι) :
    S.sideAlong e (S.tvec w) = |scl e (S.wmap w)| := by
  unfold sideAlong scl; cases e <;> simp [lx_tvec, ly_tvec]

/-- The cell index along a coordinate. -/
def cellAlong (e : Bool) (w : List ι) : ℕ :=
  if e = S.fastX (S.tvec w) then S.icell w else S.jcell w

lemma cellAlong_ne {w w' : List ι} {N : ℕ} (hw : w.length = N) (hw' : w'.length = N)
    (hc : S.tvec w = S.tvec w') (e : Bool)
    (h : 2 * S.sideAlong e (S.tvec w) ≤ |crd e (lo (S.wmap w)) - crd e (lo (S.wmap w'))|) :
    S.cellAlong e w ≠ S.cellAlong e w' := by
  have hcN : S.tvec w ∈ S.tys N := (S.mem_tys).mpr ⟨w, hw, rfl⟩
  have hr := S.rs_pos hcN
  have hR := hr.trans_le (S.rs_le_Rs _)
  obtain ⟨hrs, hRs⟩ := S.rs_Rs_eq (S.tvec w)
  unfold cellAlong
  rw [← hc]
  by_cases he : e = S.fastX (S.tvec w)
  · rw [if_pos he, if_pos he]
    have h1 : crd e (lo (S.wmap w)) = S.fmin w := by
      unfold crd lo fmin; rw [he]; try (cases S.fastX (S.tvec w) <;> rfl)
    have h2 : crd e (lo (S.wmap w')) = S.fmin w' := by
      unfold crd lo fmin; rw [he, hc]; try (cases S.fastX (S.tvec w') <;> rfl)
    have h3 : S.sideAlong e (S.tvec w) = S.rs (S.tvec w) := by
      rw [hrs, sideAlong, he]
    rw [h1, h2, h3] at h
    unfold icell; rw [← hc]
    exact floor_ne hr (S.fmin_nonneg w) (S.fmin_nonneg w') h
  · rw [if_neg he, if_neg he]
    have he' : e = !S.fastX (S.tvec w) := by cases e <;> cases h' : S.fastX (S.tvec w) <;> simp_all
    have h1 : crd e (lo (S.wmap w)) = S.smin w := by
      unfold crd lo smin; rw [he']; try (cases S.fastX (S.tvec w) <;> rfl)
    have h2 : crd e (lo (S.wmap w')) = S.smin w' := by
      unfold crd lo smin; rw [he', hc]; try (cases S.fastX (S.tvec w') <;> rfl)
    have h3 : S.sideAlong e (S.tvec w) = S.Rs (S.tvec w) := by
      rw [hRs, sideAlong, he']; try (cases S.fastX (S.tvec w) <;> rfl)
    rw [h1, h2, h3] at h
    unfold jcell; rw [← hc]
    exact floor_ne hR (S.smin_nonneg w) (S.smin_nonneg w') h

lemma abs_scl_le_one (s : List ι) (e : Bool) : |scl e (S.wmap s)| ≤ 1 := by
  have := S.sides_le s
  have h1 : S.rmax ^ s.length ≤ 1 := pow_le_one₀ S.rmax_nonneg S.rmax_lt_one.le
  unfold scl; cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith [this.1, this.2]

section concat

variable (T : DSys B L) (ws : Fin B × Fin L → List ι) (hF : ∀ v, T.F v = S.wmap (ws v))

/-- Blocks chosen by `x`, then the suffix `s`. -/
def Wd {h : ℕ} (x : Fin h → Fin B × Fin L) (s : List ι) : List ι := blk ws (List.ofFn x) ++ s

include hF

lemma wmap_Wd {h : ℕ} (x : Fin h → Fin B × Fin L) (s : List ι) :
    S.wmap (Wd ws x s) = comp (T.wmap (List.ofFn x)) (S.wmap s) := by
  rw [Wd, wmap_append, S.wmap_blk T ws hF]

lemma rect_Wd_sub {h : ℕ} (x : Fin h → Fin B × Fin L) (s : List ι) {q : ℕ} (hq : q ≤ h) :
    (S.wmap (Wd ws x s)).rect ⊆ (T.wmap (cw (extc x) q)).rect := by
  rw [S.wmap_Wd T ws hF]
  refine (rect_comp_sub _ _ (S.rect_wmap_sub s)).trans ?_
  have e : cw (extc x) h = cw (extc x) q ++ cw (fun j => extc x (q + j)) (h - q) := by
    rw [← cw_add]; congr 1; omega
  rw [← cw_extc, e]
  exact T.rect_append_sub _ _

lemma Wd_gap {h : ℕ} (x x' : Fin h → Fin B × Fin L) (s : List ι) (q : Fin h)
    (hpre : ∀ k : Fin h, k < q → x k = x' k) (hne : x q ≠ x' q) {p p' : Plane}
    (hp : p ∈ (S.wmap (Wd ws x s)).rect) (hp' : p' ∈ (S.wmap (Wd ws x' s)).rect) :
    ((x q).1 ≠ (x' q).1 → 2 * T.a2 ^ ((q:ℕ)+1) ≤ |crd (!T.b) p - crd (!T.b) p'|) ∧
    ((x q).1 = (x' q).1 → 2 * T.a1 ^ ((q:ℕ)+1) ≤ |crd T.b p - crd T.b p'|) := by
  have h1 := S.rect_Wd_sub T ws hF x s (q := (q:ℕ)+1) q.isLt
  have h2 := S.rect_Wd_sub T ws hF x' s (q := (q:ℕ)+1) q.isLt
  have hs : ∀ y : Fin h → Fin B × Fin L, cw (extc y) ((q:ℕ)+1) = cw (extc y) q ++ [y q] := by
    intro y; rw [cw_add]; simp [cw, extc]
  have hcw : cw (extc x) q = cw (extc x') q := by
    simp only [cw]; congr 1; funext k
    have hk : (k:ℕ) < h := k.isLt.trans q.isLt
    simp only [extc, dif_pos hk]
    exact hpre ⟨k, hk⟩ (Fin.mk_lt_mk.mpr k.isLt)
  rw [hs] at h1 h2
  rw [hcw] at h1
  have g := T.gap_list (cw (extc x') q) hne (h1 hp) (h2 hp')
  rwa [cw_length] at g

lemma side_Wd {h : ℕ} (x : Fin h → Fin B × Fin L) (s : List ι) :
    S.sideAlong T.b (S.tvec (Wd ws x s)) = T.a1 ^ h * |scl T.b (S.wmap s)| ∧
    S.sideAlong (!T.b) (S.tvec (Wd ws x s)) = T.a2 ^ h * |scl (!T.b) (S.wmap s)| := by
  rw [S.sideAlong_tvec, S.sideAlong_tvec, S.wmap_Wd T ws hF,
    scl_comp_diag (T.wmap_diag _).1, scl_comp_diag (T.wmap_diag _).1, abs_mul, abs_mul,
    (T.abs_scl _).1, (T.abs_scl _).2, List.length_ofFn]
  exact ⟨rfl, rfl⟩

/-- **Distinct choices occupy distinct cells.** -/
lemma Wd_cells {h : ℕ} (hty : ∀ v v', S.tvec (ws v) = S.tvec (ws v')) {n' : ℕ}
    (hlen : ∀ v, (ws v).length = n') (x x' : Fin h → Fin B × Fin L) (s : List ι)
    (hcell : S.icell (Wd ws x s) = S.icell (Wd ws x' s))
    (hcell' : S.jcell (Wd ws x s) = S.jcell (Wd ws x' s)) : x = x' := by
  by_contra hne
  obtain ⟨q, hpre, hq⟩ := first_diff hne
  have hlen' : ∀ y : Fin h → Fin B × Fin L, (Wd ws y s).length = h * n' + s.length := by
    intro y; rw [Wd, List.length_append, S.len_blk T ws hF hlen, List.length_ofFn]
  have hv0 : Fin B × Fin L := default
  have hty' : S.tvec (Wd ws x s) = S.tvec (Wd ws x' s) := by
    rw [Wd, Wd, tvec_append, tvec_append, S.wmap_blk T ws hF, S.wmap_blk T ws hF,
      S.tvec_blk T ws hF hty hv0, S.tvec_blk T ws hF hty hv0, List.length_ofFn, List.length_ofFn,
      (T.wmap_diag _).1, (T.wmap_diag _).1]
  have hcl : ∀ e, S.cellAlong e (Wd ws x s) = S.cellAlong e (Wd ws x' s) := by
    intro e; unfold cellAlong; rw [hty']; split_ifs
    · exact hcell
    · exact hcell'
  have g := S.Wd_gap T ws hF x x' s q hpre hq (lo_mem _) (lo_mem _)
  have hsd := S.side_Wd T ws hF x s
  by_cases hr : (x q).1 = (x' q).1
  · refine S.cellAlong_ne (hlen' x) (hlen' x') hty' T.b ?_ (hcl T.b)
    refine le_trans ?_ (g.2 hr)
    rw [hsd.1]
    have := S.abs_scl_le_one s T.b
    have hp : T.a1 ^ h ≤ T.a1 ^ ((q:ℕ)+1) := pow_le_pow_of_le_one T.a1_pos.le T.a1_le_one q.isLt
    nlinarith [pow_nonneg T.a1_pos.le h, abs_nonneg (scl T.b (S.wmap s))]
  · refine S.cellAlong_ne (hlen' x) (hlen' x') hty' (!T.b) ?_ (hcl (!T.b))
    refine le_trans ?_ (g.1 hr)
    rw [hsd.2]
    have := S.abs_scl_le_one s (!T.b)
    have hp : T.a2 ^ h ≤ T.a2 ^ ((q:ℕ)+1) := pow_le_pow_of_le_one T.a2_pos.le T.a2_le_one q.isLt
    nlinarith [pow_nonneg T.a2_pos.le h, abs_nonneg (scl (!T.b) (S.wmap s))]

/-- **At most `L^h` choices per final row** when the final fast axis is that of the blocks. -/
lemma Wd_row {h : ℕ} (hty : ∀ v v', S.tvec (ws v) = S.tvec (ws v')) {n' : ℕ}
    (hlen : ∀ v, (ws v).length = n') (s : List ι)
    (hfast : ∀ x : Fin h → Fin B × Fin L, S.fastX (S.tvec (Wd ws x s)) = T.b) (j : ℕ) :
    ((Finset.univ.filter fun x : Fin h → Fin B × Fin L => S.jcell (Wd ws x s) = j).card) ≤
      L ^ h := by
  classical
  have hlen' : ∀ y : Fin h → Fin B × Fin L, (Wd ws y s).length = h * n' + s.length := by
    intro y; rw [Wd, List.length_append, S.len_blk T ws hF hlen, List.length_ofFn]
  have hv0 : Fin B × Fin L := default
  have hty' : ∀ x x' : Fin h → Fin B × Fin L, S.tvec (Wd ws x s) = S.tvec (Wd ws x' s) := by
    intro x x'
    rw [Wd, Wd, tvec_append, tvec_append, S.wmap_blk T ws hF, S.wmap_blk T ws hF,
      S.tvec_blk T ws hF hty hv0, S.tvec_blk T ws hF hty hv0, List.length_ofFn, List.length_ofFn,
      (T.wmap_diag _).1, (T.wmap_diag _).1]
  have hf : ∀ (q : ℕ) (U : Finset (Fin B × Fin L)),
      (∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → v.1 = v'.1) → U.card ≤ L := by
    intro q U hU
    have hinj : Set.InjOn Prod.snd (U : Set (Fin B × Fin L)) := fun v hv v' hv' e => by
      by_contra hne; exact hne (Prod.ext (hU v hv v' hv' hne) e)
    calc U.card = (U.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
      _ = L := by simp
  have := tree_count (fun _ v v' => v.1 = v'.1) (fun _ => L) hf h
    (Finset.univ.filter fun x : Fin h → Fin B × Fin L => S.jcell (Wd ws x s) = j) ?_
  · simpa using this
  intro x hx y hy q hpre hne
  by_contra hr
  have hxj := (Finset.mem_filter.mp hx).2
  have hyj := (Finset.mem_filter.mp hy).2
  have g := (S.Wd_gap T ws hF x y s q hpre hne (lo_mem _) (lo_mem _)).1 hr
  have hsd := (S.side_Wd T ws hF x s).2
  have hc := S.cellAlong_ne (hlen' x) (hlen' y) (hty' x y) (!T.b) ?_
  · apply hc
    unfold cellAlong
    have h1 : ¬ (!T.b) = S.fastX (S.tvec (Wd ws x s)) := by rw [hfast]; cases T.b <;> simp
    have h2 : ¬ (!T.b) = S.fastX (S.tvec (Wd ws y s)) := by rw [hfast]; cases T.b <;> simp
    rw [if_neg h1, if_neg h2, hxj, hyj]
  · refine le_trans ?_ g
    rw [hsd]
    have := S.abs_scl_le_one s (!T.b)
    have hp : T.a2 ^ h ≤ T.a2 ^ ((q:ℕ)+1) := pow_le_pow_of_le_one T.a2_pos.le T.a2_le_one q.isLt
    nlinarith [pow_nonneg T.a2_pos.le h, abs_nonneg (scl (!T.b) (S.wmap s))]

end concat

end PSys
end Carpet
end
end Okamoto
