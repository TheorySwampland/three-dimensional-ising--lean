module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Point
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceClosure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! Separate one displacement from the remaining spacetime coordinates.
The removed slot can be anywhere in the list. The test variables are
jointly continuous and the inverse coordinate change preserves volume. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open MeasureTheory QFTInfra.Foundation

variable {n : ℕ}

/-- Put the displacement in the first slot and keep the other points in order. -/
def splitCoordinates (j : Fin (n+1)) (i : Fin n) :
    Config 2 (n+1) ≃L[ℝ] Config 2 (n+1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => Fin.cons (y j - y (j.succAbove i)) (y ∘ j.succAbove)
      invFun := fun z => j.insertNth (Fin.tail z i + z 0) (Fin.tail z)
      left_inv := fun y => by
        dsimp only
        rw [Fin.tail_cons, Fin.cons_zero, Function.comp_apply,
          add_comm (y (j.succAbove i)), sub_add_cancel]
        exact Fin.insertNth_self_removeNth j y
      right_inv := fun z => by
        dsimp only
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_sub_cancel_left,
          Fin.insertNth_comp_succAbove, Fin.cons_self_tail]
      map_add' := fun y z => by
        funext k
        cases k using Fin.cases <;> simp [add_sub_add_comm]
      map_smul' := fun c y => by
        funext k
        cases k using Fin.cases <;> simp [smul_sub] }

/-- Tensoring the spectator test with one leading letter. -/
def prependLinear :
    Test 2 n →ₗ[ℂ] SchwartzMap (Point 2) ℂ →L[ℂ] Test 2 (n+1) where
  toFun f :=
    { toFun := fun g => g.prependField f
      map_add' := fun g h => by
        change (g + h).prependField f = g.prependField f + h.prependField f
        rw [SchwartzMap.prependField_add_left]
      map_smul' := fun c g => by
        change (c • g).prependField f = c • g.prependField f
        rw [SchwartzMap.prependField_smul_left]
      cont := SchwartzMap.prependField_continuous_left f }
  map_add' f h := by
    apply ContinuousLinearMap.ext
    intro g
    exact map_add (SchwartzMap.prependFieldCLMRight g) f h
  map_smul' c f := by
    apply ContinuousLinearMap.ext
    intro g
    exact map_smul (SchwartzMap.prependFieldCLMRight g) c f

theorem continuous_prepend :
    Continuous (fun p : Test 2 n × SchwartzMap (Point 2) ℂ => p.2.prependField p.1) :=
  SchwartzMap.prependField_continuous.comp (continuous_snd.prodMk continuous_fst)

/-- Pull the tensor of the displacement test and spectator test back to
the original slots. Both arguments are complex linear. -/
def splitTest (j : Fin (n+1)) (i : Fin n) :
    Test 2 n →L[ℂ] SchwartzMap (Point 2) ℂ →L[ℂ] Test 2 (n+1) :=
  let L : Test 2 (n+1) →L[ℂ] Test 2 (n+1) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitCoordinates j i)
  let B : (SchwartzMap (Point 2) ℂ →L[ℂ] Test 2 (n+1)) →L[ℂ]
      SchwartzMap (Point 2) ℂ →L[ℂ] Test 2 (n+1) :=
    L.postcomp (SchwartzMap (Point 2) ℂ)
  B.comp { prependLinear with
    cont := ContinuousLinearMap.continuous_of_continuous_uncurry prependLinear continuous_prepend }

theorem splitTest_apply (j : Fin (n+1)) (i : Fin n) (f : Test 2 n)
    (g : SchwartzMap (Point 2) ℂ) (y : Config 2 (n+1)) :
    splitTest j i f g y = f (y ∘ j.succAbove) * g (y j - y (j.succAbove i)) := by
  let z : Config 2 (n+1) := Fin.cons (y j - y (j.succAbove i)) (y ∘ j.succAbove)
  change g.prependField f z = _
  rw [SchwartzMap.prependField_apply]
  change g (z 0) * f (Fin.tail z) = _
  rw [show z 0 = y j - y (j.succAbove i) from Fin.cons_zero _ _,
    show Fin.tail z = y ∘ j.succAbove from Fin.tail_cons _ _, mul_comm]

theorem continuous_splitTest (j : Fin (n+1)) (i : Fin n) :
    Continuous (fun p : Test 2 n × SchwartzMap (Point 2) ℂ => splitTest j i p.1 p.2) := by
  let L : Test 2 (n+1) →L[ℂ] Test 2 (n+1) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitCoordinates j i)
  exact L.continuous.comp continuous_prepend

/-- Translate the new coordinate at fixed spectators, swap the factors,
then insert the translated point in its prescribed slot. -/
theorem split_preserving (j : Fin (n+1)) (i : Fin n) :
    MeasurePreserving (fun p : Config 2 n × Point 2 =>
      (j.insertNth (p.1 i + p.2) p.1 : Config 2 (n+1))) := by
  have hs : MeasurePreserving (fun p : Config 2 n × Point 2 => (p.1, p.1 i + p.2)) := by
    refine (MeasurePreserving.id (volume : Measure (Config 2 n))).skew_product
      (g := fun x w => x i + w) ?_ ?_
    · exact ((measurable_pi_apply i).comp measurable_fst).add measurable_snd
    · exact Filter.Eventually.of_forall fun x => (measurePreserving_add_left volume (x i)).map_eq
  have ht : MeasurePreserving (Prod.swap : Config 2 n × Point 2 → Point 2 × Config 2 n) :=
    Measure.measurePreserving_swap
  have hu : MeasurePreserving (fun p : Point 2 × Config 2 n =>
      (j.insertNth p.1 p.2 : Config 2 (n+1))) :=
    (volume_preserving_piFinSuccAbove (fun _ => Point 2) j).symm _
  exact hu.comp (ht.comp hs)

/-- Fubini in the original background variables and the relative displacement. -/
theorem split_integral (j : Fin (n+1)) (i : Fin n) (F : Config 2 (n+1) → ℂ)
    (hF : Integrable F) :
    (∫ y, F y) = ∫ x : Config 2 n, ∫ w : Point 2, F (j.insertNth (x i + w) x) := by
  have hm := split_preserving j i
  have he := integral_map (f := F) hm.measurable.aemeasurable
    (by rw [hm.map_eq]; exact hF.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.trans (integral_prod _ (hm.integrable_comp_of_integrable hF))

#check @splitCoordinates
#print axioms splitCoordinates
#check @prependLinear
#print axioms prependLinear
#check @continuous_prepend
#print axioms continuous_prepend
#check @splitTest
#print axioms splitTest
#check @splitTest_apply
#print axioms splitTest_apply
#check @continuous_splitTest
#print axioms continuous_splitTest
#check @split_preserving
#print axioms split_preserving
#check @split_integral
#print axioms split_integral

end StressTensor.IsingIII.OPE.Buffered.Tube
end
