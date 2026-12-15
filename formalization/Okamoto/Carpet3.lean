import Okamoto.Carpet2
/-!
# Theorem 2: types, cells and the finite exponents `P_n`
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : PSys ι)

/-- Exchange the parity label. -/
def flipc (c : ι × Bool → ℕ) : ι × Bool → ℕ := fun q => c (q.1, !q.2)

/-- The parity involution of labels. -/
def flipE : ι × Bool ≃ ι × Bool where
  toFun q := (q.1, !q.2)
  invFun q := (q.1, !q.2)
  left_inv q := by simp
  right_inv q := by simp

lemma prod_flipc {M : Type*} [CommMonoid M] (f : ι × Bool → M) (c : ι × Bool → ℕ) :
    ∏ q, f q ^ flipc c q = ∏ q, f (q.1, !q.2) ^ c q :=
  Fintype.prod_equiv flipE _ _ fun q => by simp [flipc, flipE]

lemma sum_flipc (g : ι → ℕ → ℕ) (c : ι × Bool → ℕ) :
    ∑ q, g q.1 (flipc c q) = ∑ q, g q.1 (c q) :=
  Fintype.sum_equiv flipE _ _ fun q => by simp [flipc, flipE]

lemma prod_single_add {M : Type*} [CommMonoid M] (f : ι × Bool → M) (q0 : ι × Bool)
    (c : ι × Bool → ℕ) : ∏ q, f q ^ ((Pi.single q0 1 : ι × Bool → ℕ) + c) q =
      f q0 * ∏ q, f q ^ c q := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single q0 fun q hq => by simp [Pi.single_apply, hq]]
  simp

namespace PSys

/-- Letter counts split by the parity of the swaps before the letter. -/
def tvec : List ι → ι × Bool → ℕ
  | [] => 0
  | i :: w => Pi.single (i, false) 1 + (if (S.F i).sw then flipc (tvec w) else tvec w)

/-- The coefficient feeding the output `x` at parity `q.2`. -/
def coefx (q : ι × Bool) : ℝ := if q.2 then (S.F q.1).cy else (S.F q.1).cx

/-- The coefficient feeding the output `y` at parity `q.2`. -/
def coefy (q : ι × Bool) : ℝ := if q.2 then (S.F q.1).cx else (S.F q.1).cy

def cxOf (c : ι × Bool → ℕ) : ℝ := ∏ q, S.coefx q ^ c q
def cyOf (c : ι × Bool → ℕ) : ℝ := ∏ q, S.coefy q ^ c q

lemma cxOf_flip (c : ι × Bool → ℕ) : S.cxOf (flipc c) = S.cyOf c := by
  unfold cxOf cyOf; rw [prod_flipc]; congr 1; funext q
  rcases q with ⟨j, b⟩; cases b <;> simp [coefx, coefy]

lemma cyOf_flip (c : ι × Bool → ℕ) : S.cyOf (flipc c) = S.cxOf c := by
  unfold cxOf cyOf; rw [prod_flipc]; congr 1; funext q
  rcases q with ⟨j, b⟩; cases b <;> simp [coefx, coefy]

/-- **The type determines the linear part.** -/
lemma wmap_lin (w : List ι) : (S.wmap w).cx = S.cxOf (S.tvec w) ∧
    (S.wmap w).cy = S.cyOf (S.tvec w) := by
  induction w with
  | nil => simp [tvec, cxOf, cyOf, idm]
  | cons i w ih =>
    rw [wmap_cons, tvec]
    cases hs : (S.F i).sw
    · simp only [comp, hs, if_false, Bool.false_eq_true]
      rw [cxOf, cyOf, prod_single_add, prod_single_add, ← cxOf, ← cyOf, ← ih.1, ← ih.2]
      simp [coefx, coefy]
    · simp only [comp, hs, if_true]
      rw [cxOf, cyOf, prod_single_add, prod_single_add, ← cxOf, ← cyOf, cxOf_flip, cyOf_flip,
        ← ih.1, ← ih.2]
      simp [coefx, coefy]

/-- Number of swapping letters counted by a type. -/
def swSum (c : ι × Bool → ℕ) : ℕ := ∑ q, if (S.F q.1).sw then c q else 0

lemma wmap_sw (w : List ι) : (S.wmap w).sw = decide (S.swSum (S.tvec w) % 2 = 1) := by
  induction w with
  | nil => simp [tvec, swSum, idm]
  | cons i w ih =>
    rw [wmap_cons, tvec, comp, ih]
    have hflip : S.swSum (flipc (S.tvec w)) = S.swSum (S.tvec w) := by
      unfold swSum
      exact sum_flipc (fun j n => if (S.F j).sw then n else 0) _
    have hsingle : S.swSum (Pi.single (i, false) 1 + (if (S.F i).sw then flipc (S.tvec w)
        else S.tvec w)) = (if (S.F i).sw then 1 else 0) + S.swSum (S.tvec w) := by
      unfold swSum
      simp only [Pi.add_apply, ite_add_zero]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_eq_single (i, false) fun q hq => by simp [Pi.single_apply, hq]]
        simp
      · split_ifs with h
        · exact sum_flipc (fun j n => if (S.F j).sw then n else 0) _
        · rfl
    rw [hsingle]
    cases hs : (S.F i).sw <;> simp only [hs, if_true, if_false, Bool.false_eq_true,
      Bool.false_xor, Bool.true_xor, zero_add] <;>
      rcases Nat.mod_two_eq_zero_or_one (S.swSum (S.tvec w)) with h | h <;> simp [h, Nat.add_mod]

lemma sum_tvec (w : List ι) : ∑ q, S.tvec w q = w.length := by
  induction w with
  | nil => simp [tvec]
  | cons i w ih =>
    simp only [tvec, List.length_cons, Pi.add_apply]
    rw [Finset.sum_add_distrib, Fintype.sum_eq_single (i, false) fun q hq => by
      simp [Pi.single_apply, hq]]
    split_ifs
    · have h : ∑ q, flipc (S.tvec w) q = ∑ q, S.tvec w q := sum_flipc (fun _ n => n) (S.tvec w)
      rw [h, ih]; simp; ring
    · rw [ih]; simp; ring

/-- Words of length `n`. -/
def iwords (n : ℕ) : Finset (List ι) := (Finset.univ : Finset (Fin n → ι)).image List.ofFn

lemma mem_iwords {n : ℕ} {w : List ι} : w ∈ iwords n ↔ w.length = n := by
  constructor
  · rintro h; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h; simp
  · intro h; subst h
    exact Finset.mem_image.mpr ⟨fun k => w.get k, Finset.mem_univ _, List.ofFn_get w⟩

/-- The types at length `n`. -/
def tys (n : ℕ) : Finset (ι × Bool → ℕ) := (iwords n).image S.tvec

lemma tvec_le {w : List ι} (q : ι × Bool) : S.tvec w q ≤ w.length := by
  rw [← S.sum_tvec w]; exact Finset.single_le_sum (f := S.tvec w) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ q)

/-- **Polynomially many types.** -/
lemma card_tys (n : ℕ) : (S.tys n).card ≤ (n+1) ^ Fintype.card (ι × Bool) := by
  classical
  have hle : ∀ c ∈ S.tys n, ∀ q, c q < n + 1 := by
    intro c hc q
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    have := S.tvec_le (w := w) q
    rw [mem_iwords.mp hw] at this; omega
  have := Finset.card_le_card_of_injOn (s := S.tys n) (t := (Finset.univ : Finset (ι × Bool → Fin (n+1))))
    (fun c q => (⟨c q % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1)))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro c hc c' hc' he
      funext q
      have := congrArg Fin.val (congrFun he q)
      simp only at this
      rwa [Nat.mod_eq_of_lt (hle c hc q), Nat.mod_eq_of_lt (hle c' hc' q)] at this)
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

lemma tys_nonempty [Nonempty ι] (n : ℕ) : (S.tys n).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨_, Finset.mem_image.mpr ⟨List.replicate n i, mem_iwords.mpr (by simp), rfl⟩⟩

end PSys
end Carpet
end
end Okamoto
