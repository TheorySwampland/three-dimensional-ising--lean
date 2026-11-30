module

public import NonzeroQFT.InsertionRealStep
public import NonzeroQFT.OrderedProductGeometry

/-! Physical coordinates and the canonical real point vector of an ordered cluster. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom Set

/-- Undo the ordering of spatial coordinates used by the native spectral frame. -/
def orderedPhysicalPoint (i : Fin 3) (z : Fin 3 → ℝ) : Point 2 :=
  i.insertNth (z 0) (fun j : Fin 2 => z j.succ)

@[simp] theorem orderedPhysicalPoint_time (i : Fin 3) (z : Fin 3 → ℝ) :
    orderedPhysicalPoint i z i = z 0 :=
  Fin.insertNth_apply_same i _ _

@[simp] theorem orderedPhysicalPoint_transverse (i : Fin 3) (z : Fin 3 → ℝ) (j : Fin 2) :
    orderedPhysicalPoint i z (i.succAbove j) = z j.succ :=
  Fin.insertNth_apply_succAbove i _ _ j

theorem orderedPhysicalPoint_add (i : Fin 3) (z w : Fin 3 → ℝ) :
    orderedPhysicalPoint i (z + w) = orderedPhysicalPoint i z + orderedPhysicalPoint i w := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;>
    simp only [Pi.add_apply, orderedPhysicalPoint_time, orderedPhysicalPoint_transverse]

theorem orderedPhysicalPoint_timeShift (i : Fin 3) (t : ℝ) :
    orderedPhysicalPoint i (Pi.single 0 t) = t • (Pi.single i 1 : Point 2) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

theorem twoPointTubeCoordinates_orderedPhysicalPoint (i : Fin 3) (x : Fin 3 → ℝ) :
    twoPointTubeCoordinates i (fun a => (orderedPhysicalPoint i x a : ℂ)) =
      fun a => (x a : ℂ) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [twoPointTubeCoordinates]

theorem orderedPhysicalPoint_twoPointTubeCoordinates (i : Fin 3) (x : Point 2) :
    orderedPhysicalPoint i (fun j => (twoPointTubeCoordinates i (fun k => (x k : ℂ)) j).re) = x := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;>
    simp [twoPointTubeCoordinates]

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}

/-- The actual point vector, independently of the delay used to approximate it. -/
def canonicalOrderedPointWord {i : Fin 3} (D : Datum μ (coordinateFieldMirror i))
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x})
    {k : ℕ} (x : Config 2 k) : Hilbert D :=
  if h : (∀ a, 0 < x a i) ∧ Function.Injective x then
    pointOrbit D hM hK hc (show (0 : ℝ) < 1 by norm_num) x h.1 h.2 0
  else 0

theorem isPointWord_canonicalOrderedPointWord {i : Fin 3} (D : Datum μ (coordinateFieldMirror i))
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x})
    {k : ℕ} (x : Config 2 k) (hx : ∀ a, 0 < x a i) (hxi : Function.Injective x) :
    IsPointWord D x (canonicalOrderedPointWord D hM hK hc x) := by
  unfold canonicalOrderedPointWord
  rw [dite_eq_left ⟨hx, hxi⟩]
  exact isPointWord_pointOrbit_zero D hM hK hc (by norm_num) x hx hxi

theorem canonicalOrderedPointWord_empty {i : Fin 3} (D : Datum μ (coordinateFieldMirror i))
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x})
    (x : Config 2 0) : canonicalOrderedPointWord D hM hK hc x = vacuum D := by
  have hx (a : Fin 0) : 0 < x a i := Fin.elim0 a
  have hxi : Function.Injective x := fun a => Fin.elim0 a
  exact (isPointWord_canonicalOrderedPointWord D hM hK hc x hx hxi).eq
    (isPointWord_vacuum D x) (fun a => Fin.elim0 a)

theorem isPointWord_finCast {m : FieldMirror} {D : Datum μ m}
    {n l : ℕ} (h : n = l) {x : Config 2 n} {w : Hilbert D} (hx : IsPointWord D x w) :
    IsPointWord D (fun j : Fin l => x (j.cast h.symm)) w := by
  subst l
  exact hx

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
