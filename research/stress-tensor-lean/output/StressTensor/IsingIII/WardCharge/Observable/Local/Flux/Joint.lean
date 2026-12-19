module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Analytic

/-! The physical current is jointly analytic in its position and the
finite background. In particular the polynomial velocity does not
create a singularity at the origin. -/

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

private theorem velocity_analytic (g : Generator) :
    ContDiff ℝ ω (ConformalCharge.velocity g) := by
  have hr (v : Point 2) : radius v ^ 2 = ∑ i, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  refine contDiff_pi.mpr fun i => ?_
  simp only [ConformalCharge.velocity, hr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  fun_prop

theorem physical_joint_analytic (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (hu : u ∉ Set.range x) (g : Generator) :
    AnalyticAt ℝ (fun q : Point 2 × Config 2 n => physical K τ l q.2 g q.1)
      (u, x) := by
  refine ContDiffAt.analyticAt (contDiffAt_pi.mpr fun i => ?_)
  unfold physical
  refine ContDiffAt.sum fun j _ => ?_
  have hv : ContDiff ℝ ω (fun q : Point 2 × Config 2 n =>
      (ConformalCharge.velocity g q.1 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp (velocity_analytic g) j).comp contDiff_fst)
  exact hv.contDiffAt.mul (component_joint_analytic hK τ l hx hu i j).contDiffAt

theorem physical_analytic (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (hu : u ∉ Set.range x) (g : Generator) :
    AnalyticAt ℝ (physical K τ l x g) u := by
  have h : AnalyticAt ℝ (fun v : Point 2 => (v, x)) u :=
    (contDiffAt_id.prodMk contDiffAt_const).analyticAt
  simpa only [Function.comp_def] using
    (physical_joint_analytic hK τ l hx hu g).comp_of_eq h rfl

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
