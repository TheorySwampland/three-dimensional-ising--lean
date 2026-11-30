module

public import NonzeroQFT.InsertionOSSpace
public import NonzeroQFT.HankelBump
import NonzeroQFT.HankelMirrorVolume
import NonzeroQFT.HankelSeparatedBall
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Positive-side probe tuples and their reflected OS pairings. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom
open scoped InnerProductSpace

/-- Reflection preserves the sign and mass of a bump and transports its supporting ball. -/
theorem IsUnitBumpAt.reflectTest {f : RealTest} {x : Point 2} {r : ℝ}
    (hf : IsUnitBumpAt f x r) (m : FieldMirror) :
    IsUnitBumpAt (m.reflectTest f) (m.reflect.symm x)
      (‖m.reflect.symm.toContinuousLinearMap‖ * r) :=
  ⟨fun y => hf.nonneg (m.reflect y), (m.integral_reflectTest f).trans hf.mass,
    m.support_reflectTest_subset_closedBall hf.support⟩

namespace InsertionOS

variable {μ : FieldLaw} {m : FieldMirror}

/-- A bump supported in a positive-side ball defines a compactly supported OS probe. -/
def Probe.ofUnitBumpAt {f : RealTest} {x : Point 2} {r : ℝ}
    (hf : IsUnitBumpAt f x r) (hpos : ∀ y ∈ Metric.closedBall x r, 0 < m.level y) : Probe m :=
  ⟨f, (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
      (closure_minimal hf.support Metric.isClosed_closedBall),
    fun y hy => by_contra fun h => (not_lt_of_ge hy) (hpos y (hf.support h))⟩

/-- The word with the given positive-side smearings, in tuple order. -/
def wordOfProbes {n : ℕ} (f : Fin n → Probe m) : Word m := List.ofFn f

@[simp] theorem wordOfProbes_length {n : ℕ} (f : Fin n → Probe m) :
    (wordOfProbes f).length = n :=
  List.length_ofFn

theorem wordOfProbes_get_cast {n : ℕ} (f : Fin n → Probe m) (j : Fin (wordOfProbes f).length) :
    (wordOfProbes f).get j = f (Fin.cast (wordOfProbes_length f) j) :=
  List.get_ofFn f j

private theorem prod_wordOfProbes_get {n : ℕ} (f : Fin n → Probe m) (h : Probe m → ℝ) :
    (∏ i : Fin (wordOfProbes f).length, h ((wordOfProbes f).get i)) = (∏ i, h (f i)) := by
  calc
    _ = ((wordOfProbes f).map h).prod := by
      rw [← Fin.prod_ofFn]
      simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]
    _ = _ := by
      simp only [wordOfProbes, List.map_ofFn, Fin.prod_ofFn, Function.comp_def]

/-- The pairing in the OS Hilbert space of two probe tuples is their reflected mixed moment. -/
theorem inner_wordOfProbes (D : Datum μ m) {k l : ℕ} (f : Fin k → Probe m) (g : Fin l → Probe m) :
    ⟪(word D (wordOfProbes f) : Hilbert D), (word D (wordOfProbes g) : Hilbert D)⟫_ℂ =
      (mixedMoment μ (Fin.append (fun i => m.reflectTest (f i).val) (fun j => (g j).val)) : ℂ) := by
  rw [UniformSpace.Completion.inner_coe, inner_word, kernel]
  congr 1
  unfold mixedMoment
  apply integral_congr_ae
  filter_upwards with ω
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [prod_wordOfProbes_get f (fun a => ω (m.reflectTest a.val)),
    prod_wordOfProbes_get g (fun a => ω a.val)]

/-- The square norm of a probe tuple is its real reflected moment. -/
theorem norm_sq_wordOfProbes (D : Datum μ m) {k : ℕ} (f : Fin k → Probe m) :
    ‖(word D (wordOfProbes f) : Hilbert D)‖ ^ 2 =
      mixedMoment μ (Fin.append (fun i => m.reflectTest (f i).val) (fun j => (f j).val)) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_wordOfProbes]
  rfl

end InsertionOS
end ConstructiveQFT.Model.Ising3D.ScalingLimit
