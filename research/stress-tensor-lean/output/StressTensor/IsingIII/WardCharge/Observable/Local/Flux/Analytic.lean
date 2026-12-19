module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Physical

/-! Joint real analyticity of the extra Euclidean stress insertion and
the background. The new point may be at the same time as a background
point provided their spatial coordinates differ. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open ConformalCharge (Generator)

variable {Λ : Type*} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ} {n : ℕ}
    {x : Config 2 n} {u : Point 2}

/-- Adjoining the stress to a moving background is a linear change of
coordinates on the configuration space. -/
theorem component_joint_analytic (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (hu : u ∉ Set.range x) (i j : Fin 3) :
    AnalyticAt ℝ (fun q : Point 2 × Config 2 n => stressComponent K τ l q.2 q.1 i j)
      (u, x) := by
  let L : Point 2 × Config 2 n →L[ℝ] Config 2 (n + 1) :=
    (Fin.consEquivL ℝ (fun _ : Fin (n + 1) => Point 2)).toContinuousLinearMap
  have h := hK.analytic _ (Fin.cons (τ i j) l) (Fin.cons u x)
    (Fin.cons_injective_iff.mpr ⟨hu, hx⟩)
  exact (analyticAt_const (v := (wickFactor i j)⁻¹)).fun_mul
    (h.comp_of_eq (L.analyticAt (u, x)) rfl)

/-- In particular each component is analytic in the insertion alone. -/
theorem component_analytic (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (hu : u ∉ Set.range x) (i j : Fin 3) :
    AnalyticAt ℝ (fun v => stressComponent K τ l x v i j) u := by
  have h : AnalyticAt ℝ (fun v : Point 2 => (v, x)) u :=
    (contDiffAt_id.prodMk contDiffAt_const).analyticAt
  exact (component_joint_analytic hK τ l hx hu i j).comp_of_eq h rfl

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
