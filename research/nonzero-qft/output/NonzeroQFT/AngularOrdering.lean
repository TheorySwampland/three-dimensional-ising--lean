module

public import NonzeroQFT.RegularityNativeMirror
public import NonzeroQFT.HankelMirrorVolume
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Ordered split around two middle insertions

The left cluster is indexed outward from its cut after time reflection. The
right cluster follows its original order. Three displacements and the left
cut recover the original ordered tuple, including the two middle points.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- An injective time projection gives a permutation that sorts the points in strictly increasing
time. The permutation fixes the labels used throughout a local angular interval. -/
theorem exists_strictMono_time_reindex {n : ℕ} (i : Fin 3) (x : Config 2 n)
    (h : Function.Injective (fun a => x a i)) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (fun a => x (σ a) i) :=
  ⟨Tuple.sort (fun a => x a i),
    (Tuple.monotone_sort _).strictMono_of_injective
      (h.comp (Tuple.sort (fun a => x a i)).injective)⟩

/-- The finite labels of the reflected left cluster, the two insertions and
the right cluster, in their respective orders. -/
def angularOrderingIndex (k : ℕ) : Fin k ⊕ (Fin 2 ⊕ Fin k) ≃ Fin (2 * k + 2) :=
  ((Equiv.sumCongr Fin.revPerm finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by omega))

@[simp] theorem angularOrderingIndex_left_val {k : ℕ} (a : Fin k) :
    (angularOrderingIndex k (.inl a)).val = k - (a.val + 1) := by
  rfl

@[simp] theorem angularOrderingIndex_middle_val {k : ℕ} (a : Fin 2) :
    (angularOrderingIndex k (.inr (.inl a))).val = k + a.val := by
  rfl

@[simp] theorem angularOrderingIndex_right_val {k : ℕ} (a : Fin k) :
    (angularOrderingIndex k (.inr (.inr a))).val = k + (2 + a.val) := by
  rfl

/-- Data of the real ordered tuple in the frame based at its left cut. -/
structure AngularOrderedSplit (k : ℕ) where
  anchor : Point 2
  left : Config 2 k
  right : Config 2 k
  firstLink : Point 2
  middleLink : Point 2
  lastLink : Point 2

namespace AngularOrderedSplit

/-- The three links in forward time order. -/
def link {k : ℕ} (D : AngularOrderedSplit k) : Config 2 3 :=
  ![D.firstLink, D.middleLink, D.lastLink]

/-- Reconstruct the original labels by undoing the left reflection and adding
the intervening displacements. -/
def reconstruct {k : ℕ} (D : AngularOrderedSplit k) (i : Fin 3) :
    Config 2 (2 * k + 2) := fun a =>
  match (angularOrderingIndex k).symm a with
  | .inl b => D.anchor + (coordinateFieldMirror i).reflect (D.left b)
  | .inr (.inl b) =>
    if b = 0 then D.anchor + D.firstLink else D.anchor + D.firstLink + D.middleLink
  | .inr (.inr b) => D.anchor + D.firstLink + D.middleLink + D.lastLink + D.right b

end AngularOrderedSplit

/-- Split at the two midpoint cuts. For the empty clusters the two cuts lie
half a central link outward from the two middle points. -/
def angularOrderedSplit {k : ℕ} (i : Fin 3) (x : Config 2 (2 * k + 2)) :
    AngularOrderedSplit k :=
  let index := angularOrderingIndex k
  let p := x (index (.inr (.inl 0)))
  let q := x (index (.inr (.inl 1)))
  let cL := if h : 0 < k then (1 / 2 : ℝ) • (x (index (.inl ⟨0, h⟩)) + p)
    else p - (1 / 2 : ℝ) • (q - p)
  let cR := if h : 0 < k then (1 / 2 : ℝ) • (q + x (index (.inr (.inr ⟨0, h⟩))))
    else q + (1 / 2 : ℝ) • (q - p)
  ⟨cL, fun b => (coordinateFieldMirror i).reflect (x (index (.inl b)) - cL),
    fun b => x (index (.inr (.inr b))) - cR, p - cL, q - p, cR - q⟩

/-- The cuts and relative points encode the whole ordered tuple in its original
labels, also when both clusters are empty. -/
theorem angularOrderedSplit_reconstruct {k : ℕ} (i : Fin 3)
    (x : Config 2 (2 * k + 2)) :
    (angularOrderedSplit i x).reconstruct i = x := by
  funext a
  obtain ⟨b, rfl⟩ := (angularOrderingIndex k).surjective a
  have hone : (1 : Fin 2) ≠ 0 := by decide
  cases b with
  | inl b =>
    simp only [AngularOrderedSplit.reconstruct, Equiv.symm_apply_apply]
    change _ + (coordinateFieldMirror i).reflect ((coordinateFieldMirror i).reflect
      (x (angularOrderingIndex k (.inl b)) - _)) = _
    rw [(coordinateFieldMirror i).reflect_involutive, ← add_sub_assoc]
    exact add_sub_cancel_left (angularOrderedSplit i x).anchor _
  | inr b =>
    cases b with
    | inl b =>
      fin_cases b <;>
        by_cases hk : 0 < k <;>
        simp only [AngularOrderedSplit.reconstruct, Equiv.symm_apply_apply, angularOrderedSplit,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, hone, ite_false, ite_true, hk, dite_true,
          dite_false] <;> abel
    | inr b =>
      by_cases hk : 0 < k <;>
        simp only [AngularOrderedSplit.reconstruct, Equiv.symm_apply_apply, angularOrderedSplit,
          hk, dite_true, dite_false] <;> abel

private theorem angularOrderingIndex_left_lt_middle {k : ℕ} (a : Fin k) (b : Fin 2) :
    angularOrderingIndex k (.inl a) < angularOrderingIndex k (.inr (.inl b)) := by
  rw [Fin.lt_def, angularOrderingIndex_left_val, angularOrderingIndex_middle_val]
  omega

private theorem angularOrderingIndex_middle_lt_right {k : ℕ} (a : Fin 2) (b : Fin k) :
    angularOrderingIndex k (.inr (.inl a)) < angularOrderingIndex k (.inr (.inr b)) := by
  rw [Fin.lt_def, angularOrderingIndex_middle_val, angularOrderingIndex_right_val]
  omega

/-- Both endpoint clusters are positive and strictly ordered when the starting
tuple is strictly ordered in the chosen time coordinate. -/
theorem angularOrderedSplit_endpoint_pos {k : ℕ} {i : Fin 3} {x : Config 2 (2 * k + 2)}
    (h : StrictMono (fun a => x a i)) :
    let D := angularOrderedSplit i x
    (∀ a, 0 < D.left a i) ∧ StrictMono (fun a => D.left a i) ∧
    (∀ a, 0 < D.right a i) ∧ StrictMono (fun a => D.right a i) := by
  dsimp only
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a => ?_, fun a b hab => ?_⟩
  · have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
    have hmiddle := h (angularOrderingIndex_left_lt_middle (⟨0, hk⟩ : Fin k) 0)
    have hleft : x (angularOrderingIndex k (.inl a)) i ≤
        x (angularOrderingIndex k (.inl ⟨0, hk⟩)) i := by
      apply h.monotone
      rw [Fin.le_def, angularOrderingIndex_left_val, angularOrderingIndex_left_val]
      change k - (a.val + 1) ≤ k - (0 + 1)
      omega
    simp only [angularOrderedSplit, dite_eq_left hk, coordinateFieldMirror_reflect_apply, ite_true,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith only [hmiddle, hleft]
  · have hrev : angularOrderingIndex k (.inl b) < angularOrderingIndex k (.inl a) := by
      rw [Fin.lt_def, angularOrderingIndex_left_val, angularOrderingIndex_left_val]
      omega
    have hleft := h hrev
    simp only [angularOrderedSplit, coordinateFieldMirror_reflect_apply, ite_true, Pi.sub_apply]
    linarith only [hleft]
  · have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
    have hmiddle := h (angularOrderingIndex_middle_lt_right 1 (⟨0, hk⟩ : Fin k))
    have hright : x (angularOrderingIndex k (.inr (.inr ⟨0, hk⟩))) i ≤
        x (angularOrderingIndex k (.inr (.inr a))) i := by
      apply h.monotone
      rw [Fin.le_def, angularOrderingIndex_right_val, angularOrderingIndex_right_val]
      change k + (2 + 0) ≤ k + (2 + a.val)
      omega
    simp only [angularOrderedSplit, dite_eq_left hk, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith only [hmiddle, hright]
  · have hidx : angularOrderingIndex k (.inr (.inr a)) < angularOrderingIndex k (.inr (.inr b)) := by
      rw [Fin.lt_def, angularOrderingIndex_right_val, angularOrderingIndex_right_val]
      omega
    have hright := h hidx
    simp only [angularOrderedSplit, Pi.sub_apply]
    linarith only [hright]

/-- All three links advance the chosen time strictly. -/
theorem angularOrderedSplit_link_pos {k : ℕ} {i : Fin 3} {x : Config 2 (2 * k + 2)}
    (h : StrictMono (fun a => x a i)) (a : Fin 3) :
    0 < (angularOrderedSplit i x).link a i := by
  have hm : x (angularOrderingIndex k (.inr (.inl 0))) i <
      x (angularOrderingIndex k (.inr (.inl 1))) i := h (by
    rw [Fin.lt_def, angularOrderingIndex_middle_val, angularOrderingIndex_middle_val]
    omega)
  by_cases hk : 0 < k
  · have hl := h (angularOrderingIndex_left_lt_middle (⟨0, hk⟩ : Fin k) 0)
    have hr := h (angularOrderingIndex_middle_lt_right 1 (⟨0, hk⟩ : Fin k))
    fin_cases a <;> simp [AngularOrderedSplit.link, angularOrderedSplit, hk, smul_eq_mul] <;>
      linarith only [hm, hl, hr]
  · fin_cases a <;> simp [AngularOrderedSplit.link, angularOrderedSplit, hk, smul_eq_mul] <;>
      linarith only [hm]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
