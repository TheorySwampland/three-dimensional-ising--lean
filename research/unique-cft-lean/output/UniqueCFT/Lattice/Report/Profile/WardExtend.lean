module

public import UniqueCFT.Lattice.Report.Profile.WardFor
public import UniqueCFT.Lattice.Report.Arc.WardExtension

/-! Extension of a finite-order Ward law to a larger coefficient
algebra. The intertwiner acts on the actual normalized step, with
no choice of coordinate extension on a complementary subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity.Ward Rigidity.Arc Arc
open Rigidity.Profile (separation)
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A B H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

theorem WardFor.extend {U : Module.End A (Mark A H)} {V : Module.End B (Mark B H)}
    {K : Kernel ι (Mark A H) A} {K' : Kernel ι (Mark B H) B} {τ : ℝ} {m : ℕ}
    (hk : WardFor τ m U K) (D : Differential A B)
    (hU : ∀ y, D.project.toLinearMap.rTensor H (U y) = V (D.project.toLinearMap.rTensor H y))
    (hp : ∀ x ∈ (separation ι).region, ∀ v, D.project (K x v) =
      K' x (D.project.toLinearMap.rTensor H ∘ v))
    (hs : let _ := inducedGroup (Mark B H)
      let _ := inducedSpace (Mark B H)
      let _ := inducedGroup B
      let _ := inducedSpace B
      ∀ x ∈ (separation ι).region, Slots K' x)
    (hc : ∀ x ∈ (separation ι).region, ∀ v i (c : B) y,
      K' x (Function.update v i (c • y)) = c • K' x (Function.update v i y)) :
    WardFor τ m V K' := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedGroup B
  let _ := inducedSpace B
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let R := (U.restrictScalars ℝ).toContinuousLinearMap
  let S := (V.restrictScalars ℝ).toContinuousLinearMap
  let p := D.projectTensor H
  have he : ∀ y, p (R y) = S (p y) := hU
  change WardLaw (generator τ m R) K at hk
  change WardLaw (generator τ m S) K'
  refine hk.extend p D.projectOp (tensor_span D.project H)
    (generator_intertwine τ m he) ?_ (fun x hx v => (hp x hx v).symm) hs hc
  intro c y
  let T : Mark B H →ₗ[ℝ] Mark B H :=
    { toFun := fun z => c • z
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r z => (smul_comm r c z).symm }
  let P := T.toContinuousLinearMap
  have hh (x) : P (S x) = S (P x) := (map_smul V c x).symm
  exact (generator_intertwine τ m hh y).symm

end UniqueCFT.Report.Profile
end
