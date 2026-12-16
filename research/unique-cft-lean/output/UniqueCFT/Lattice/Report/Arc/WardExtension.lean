module

public import UniqueCFT.Analysis.Rigidity.Ward.ScalarExtension
public import UniqueCFT.Lattice.Report.Arc.MarkedLeg

/-! The Ward equation extends from the coefficient algebra of a
real jet to its tangent algebra. The projection of the differential
may be any real algebra map. No derivative of that map is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Rigidity.Arc Rigidity.Ward
open Rigidity.Profile (separation)
open scoped TensorProduct

variable {A B H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

theorem marked_generator_smul (C : Module.End A (Mark A H)) (b : ℝ) (m : ℕ) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let G := generator (Real.log b) m (markedStep b C)
    ∀ c : A, ∀ y, G (c • y) = c • G y := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  dsimp only
  intro c y
  let T : Mark A H →ₗ[ℝ] Mark A H :=
    { toFun := fun z => c • z
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r z => (smul_comm r c z).symm }
  let P := inducedOperator T
  have hp (x) : P (markedStep b C x) = markedStep b C (P x) := by
    change c • (b^3 • C x) = b^3 • C (c • x)
    rw [map_smul,smul_comm (b^3) c]
  exact (generator_intertwine (Real.log b) m hp y).symm

theorem Differential.marked_generator (D : Differential A B)
    (C : Module.End A (Mark A H)) (b : ℝ) (m : ℕ) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    let p := D.projectTensor H
    ∀ y, p (generator (Real.log b) m (markedStep b C) y) =
      generator (Real.log b) m (markedStep b (D.lowerMap C)) (p y) := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let p := D.projectTensor H
  dsimp only
  apply generator_intertwine
  intro x
  change p (b^3 • C x) = b^3 • D.lowerMap C (p x)
  rw [map_smul]
  exact congrArg ((b^3 : ℝ) • ·) (D.lower_apply C x)

theorem Differential.extend_ward {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (D : Differential A B) (C : Module.End A (Mark A H)) (b : ℝ) (m : ℕ)
    (K : Kernel ι (Mark A H) A) (K' : Kernel ι (Mark B H) B) :
    let _ := inducedGroup A
    let _ := inducedSpace A
    let _ := inducedGroup B
    let _ := inducedSpace B
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    WardLaw (generator (Real.log b) m (markedStep b C)) K →
    (∀ x ∈ (separation ι).region, ∀ v, D.project (K x v) = K' x (D.projectTensor H ∘ v)) →
    (∀ x ∈ (separation ι).region, Slots K' x) →
    (∀ x ∈ (separation ι).region, ∀ v i (c : B) y,
      K' x (Function.update v i (c • y)) = c • K' x (Function.update v i y)) →
    WardLaw (generator (Real.log b) m (markedStep b (D.lowerMap C))) K' := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedGroup B
  let _ := inducedSpace B
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  dsimp only
  intro h hk hs hc
  exact h.extend (D.projectTensor H) D.projectOp (tensor_span D.project H)
    (D.marked_generator C b m) (marked_generator_smul (D.lowerMap C) b m)
    (fun x hx v => (hk x hx v).symm) hs hc

end UniqueCFT.Report.Arc
end
