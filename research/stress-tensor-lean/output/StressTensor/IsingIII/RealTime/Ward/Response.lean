module

public import StressTensor.IsingIII.RealTime.Ward.Current
public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! One magnetic slot under an arbitrary conformal generator. Equality
of the magnetic Wick readings in a neighborhood identifies the real
derivative. The current needs to agree only off the finite background. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Ward

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (SeparatedKernel stressComponent)
open ConformalCharge (Generator velocity dilation strainWindow integrand)
open WardCharge (ConstantNear)
open WardCharge
open WardCharge.Observable.Local
open OPE.Buffered.Tube
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {n : ℕ} {Λ : Type*} {K : SeparatedKernel Λ} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} {x : Config 2 n}
    {F : ComplexConfig 2 n → ℂ}

theorem slot_value (hx : Function.Injective x) (i j : Fin n) :
    Flux.slotTest x i (x j) = if i = j then 1 else 0 :=
  (Flux.slot_germ hx i j).eq_of_nhds

theorem slot_drift (hx : Function.Injective x) (i : Fin n) (g : Generator) :
    Conformal.drift g (Flux.slotTest x i) (![],x) =
      (0,Pi.single i (velocity g (x i))) := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  change (fun j => Flux.slotTest x i (x j) • velocity g (x j)) = _
  funext j
  by_cases hj : i = j
  · subst j
    simp only [slot_value hx,ite_true,one_smul,Pi.single_eq_same]
  simp only [slot_value hx,ite_eq_right hj,zero_smul,Pi.single_eq_of_ne (Ne.symm hj)]

theorem slot_potential (hx : Function.Injective x) (i : Fin n) (g : Generator) :
    Conformal.potential Δ T.kernel ![] x ![] g (Flux.slotTest x i) =
      Δ * dilation g (x i) * T.kernel 0 n ![] x ![] := by
  simp only [Conformal.potential, Conformal.weight, slot_value hx, Finset.univ_eq_empty,
    Finset.sum_empty, mul_zero, zero_add, add_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem slot_decompose (i : Fin n) (v : Point 2) :
    (∑ a : Fin 3, v a • (Pi.single i (Pi.single a 1) : Config 2 n)) = Pi.single i v := by
  funext j b
  by_cases hj : j = i
  · subst j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  simp [Finset.sum_apply, hj]

theorem slot_derivative (i : Fin n) (v : Point 2) (D : Config 2 n →L[ℝ] ℂ) :
    (∑ a : Fin 3, (v a : ℂ) * D (Pi.single i (Pi.single a 1))) =
      D (Pi.single i v) := by
  simp only [← Complex.real_smul,← map_smul,← map_sum,slot_decompose]

theorem wick_derivative (ht : IsSmoothOffDiagonal T.kernel)
    (hx : Function.Injective x)
    (hf : ∀ᶠ X in 𝓝 x, F (wickRotate X) = (T.kernel 0 n ![] X ![] : ℂ))
    (v : Config 2 n) :
    fderiv ℝ (fun X => F (wickRotate X)) x v =
      (fderiv ℝ (Conformal.value T.kernel ![]) (![],x) (0,v) : ℂ) := by
  have he : (fun X => F (wickRotate X)) =ᶠ[𝓝 x]
      (fun X => (T.kernel 0 n ![] X ![] : ℂ)) := hf
  have hd := ((Conformal.value_smooth ht (separated_empty hx) ![]).differentiableAt
    (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const (![] : Config 2 0) x).prodMk (hasFDerivAt_id x))
  have hu := Complex.ofRealCLM.hasFDerivAt.comp x hd
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun hu.fderiv v

theorem slot_action (ht : IsSmoothOffDiagonal T.kernel)
    (hx : Function.Injective x)
    (hf : ∀ᶠ X in 𝓝 x, F (wickRotate X) = (T.kernel 0 n ![] X ![] : ℂ))
    (i : Fin n) (g : Generator) :
    (Conformal.localAction Δ T.kernel ![] x ![] g (Flux.slotTest x i) : ℂ) =
      Motion.euclidean F Δ i g x := by
  rw [Motion.euclidean, slot_derivative, wick_derivative ht hx hf,
    hf.self_of_nhds, Conformal.localAction,slot_drift hx,slot_potential hx,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]

/-- The pure magnetic response for an arbitrary slot and generator.
No time order is needed beyond the supplied local Wick identification. -/
theorem response (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {n : ℕ} {Λ : Type*} {K : SeparatedKernel Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {F : ComplexConfig 2 n → ℂ} (x : Config 2 n) (hx : Function.Injective x)
    (hf : ∀ᶠ X in 𝓝 x, F (wickRotate X) = (T.kernel 0 n ![] X ![] : ℂ))
    (hs : ∀ u, u ∉ Set.range x → ∀ i j,
      stressComponent K τ (fun _ : Fin n => σ) x u i j =
        (T.kernel 1 n ![u] x ![Matrix.single i j 1] : ℂ))
    (i : Fin n) (g : Generator) :
    Flux.response K τ n (fun _ => σ) x i g = Motion.euclidean F Δ i g x := by
  have hc : ConstantNear (Flux.slotTest x i) x :=
    fun j => ⟨_,Flux.slot_germ hx i j⟩
  have hw := (Conformal.ward_of_stress h hℓ hC hT (separated_empty hx) ![] g
    (Flux.slot_compact x i) (fun j => Fin.elim0 j) hc).2
  rw [Flux.response,Flux.slotCharge,charge_eq hT.symmetricTraceless hx hs,hw]
  exact slot_action hT.smooth hx hf i g

end StressTensor.IsingIII.RealTime.Ward
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Ward.slot_value
#check @StressTensor.IsingIII.RealTime.Ward.slot_drift
#check @StressTensor.IsingIII.RealTime.Ward.slot_potential
#check @StressTensor.IsingIII.RealTime.Ward.slot_decompose
#check @StressTensor.IsingIII.RealTime.Ward.slot_derivative
#check @StressTensor.IsingIII.RealTime.Ward.wick_derivative
#check @StressTensor.IsingIII.RealTime.Ward.slot_action
#check @StressTensor.IsingIII.RealTime.Ward.response

#print axioms StressTensor.IsingIII.RealTime.Ward.slot_value
#print axioms StressTensor.IsingIII.RealTime.Ward.slot_drift
#print axioms StressTensor.IsingIII.RealTime.Ward.slot_potential
#print axioms StressTensor.IsingIII.RealTime.Ward.slot_decompose
#print axioms StressTensor.IsingIII.RealTime.Ward.slot_derivative
#print axioms StressTensor.IsingIII.RealTime.Ward.wick_derivative
#print axioms StressTensor.IsingIII.RealTime.Ward.slot_action
#print axioms StressTensor.IsingIII.RealTime.Ward.response
