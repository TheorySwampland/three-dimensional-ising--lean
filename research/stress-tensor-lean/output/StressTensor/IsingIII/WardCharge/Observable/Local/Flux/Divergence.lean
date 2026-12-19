module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Joint
import StressTensor.IsingIII.WardCharge.Conformal.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Conservation of the Euclidean current follows from the component
identities at each separated point. The velocity derivative contracts
only the trace and the skew part of the inserted stress. -/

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
open ConformalCharge (rotation dilation)

variable {Λ : Type*} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ} {n : ℕ}
    {x : Config 2 n} {u : Point 2}

private theorem skew_sum (g : Generator) (u : Point 2) (A : Fin 3 → Fin 3 → ℂ)
    (hs : ∀ i j, A i j = A j i) : (∑ i, ∑ j, A i j * (rotation g u j i : ℂ)) = 0 := by
  let s := ∑ i, ∑ j, A i j * (rotation g u j i : ℂ)
  have hneg : s = -s := by
    unfold s
    conv =>
      lhs
      rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsk : rotation g u i j = -rotation g u j i :=
      congrArg (fun M : Tensor => M j i) (Conformal.rotation_skew g u)
    rw [hs j i, hsk, Complex.ofReal_neg, mul_neg]
  have he : (2 : ℂ) * s = 0 :=
    (two_mul s).trans ((congrArg (s + ·) hneg).trans (add_neg_cancel s))
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

private theorem velocity_contraction (g : Generator) (u : Point 2) (A : Fin 3 → Fin 3 → ℂ)
    (hs : ∀ i j, A i j = A j i) (ht : ∑ i, A i i = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, A i j *
      (fderiv ℝ (fun v => ConformalCharge.velocity g v j) u (Pi.single i 1) : ℂ)) = 0 := by
  simp only [Conformal.partial_velocity, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  rw [skew_sum g u A hs, add_zero]
  have he (i : Fin 3) :
      (∑ j, A i j * (↑(dilation g u * (Pi.single i 1 : Point 2) j) : ℂ)) =
        A i i * (dilation g u : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [he, ← Finset.sum_mul, ht, zero_mul]

private theorem current_partial (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (hu : u ∉ Set.range x) (g : Generator)
    (i : Fin 3) :
    fderiv ℝ (fun v => physical K τ l x g v i) u (Pi.single i 1) =
      ∑ j, ((ConformalCharge.velocity g u j : ℂ) *
        fderiv ℝ (fun v => stressComponent K τ l x v i j) u (Pi.single i 1) +
        stressComponent K τ l x u i j *
          (fderiv ℝ (fun v => ConformalCharge.velocity g v j) u (Pi.single i 1) : ℂ)) := by
  have hv (j : Fin 3) := (contDiff_pi.mp (Conformal.velocity_smooth g) j).differentiable
    (by simp) u
  have hv' (j : Fin 3) :
      DifferentiableAt ℝ (fun v => (ConformalCharge.velocity g v j : ℂ)) u :=
    Complex.ofRealCLM.differentiableAt.comp u (hv j)
  have hd (j : Fin 3) :
      fderiv ℝ (fun v => (ConformalCharge.velocity g v j : ℂ)) u (Pi.single i 1) =
        (fderiv ℝ (fun v => ConformalCharge.velocity g v j) u (Pi.single i 1) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ fun v => ConformalCharge.velocity g v j)
      u (Pi.single i 1) = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp u (hv j).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have ha (j) := (component_analytic hK τ l hx hu i j).differentiableAt
  unfold physical
  rw [fderiv_fun_sum (A := fun j v => (ConformalCharge.velocity g v j : ℂ) *
    stressComponent K τ l x v i j) (fun j _ => (hv' j).mul (ha j)), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (hv' j) (ha j)]
  simp only [add_apply, smul_apply, smul_eq_mul, hd]

/-- The product rule is applied only on the separated locus. -/
theorem physical_divergence (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (hu : u ∉ Set.range x) (g : Generator)
    (hs : ∀ i j, stressComponent K τ l x u i j = stressComponent K τ l x u j i)
    (ht : ∑ i, stressComponent K τ l x u i i = 0)
    (hd : ∀ j, ∑ i, fderiv ℝ (fun v => stressComponent K τ l x v i j) u (Pi.single i 1) = 0) :
    divField (physical K τ l x g) u = 0 := by
  simp only [divField, current_partial hK τ l hx hu g, Finset.sum_add_distrib]
  rw [velocity_contraction g u _ hs ht, add_zero, Finset.sum_comm]
  simp only [← Finset.mul_sum, hd, mul_zero, Finset.sum_const_zero]

theorem physical_regular (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (g : Generator)
    (hs : ∀ u ∉ Set.range x, ∀ i j, stressComponent K τ l x u i j = stressComponent K τ l x u j i)
    (ht : ∀ u ∉ Set.range x, ∑ i, stressComponent K τ l x u i i = 0)
    (hd : ∀ u ∉ Set.range x, ∀ j,
      ∑ i, fderiv ℝ (fun v => stressComponent K τ l x v i j) u (Pi.single i 1) = 0) :
    regular (Set.range x) (physical K τ l x g) :=
  fun u hu => ⟨(physical_analytic hK τ l hx hu g).contDiffAt,
    physical_divergence hK τ l hx hu g (hs u hu) (ht u hu) (hd u hu)⟩

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
