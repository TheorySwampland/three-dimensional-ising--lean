module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Boundary
public import StressTensor.IsingIII.WardCharge.Observable.Local.Slice.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Joint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The holomorphic face on a pair of adjacent orderings gives the
Euclidean time component of the current. The phase from the contracted
velocity cancels exactly one of the temporal Wick factors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {n m : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}

open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open Complex (I)
open StressTensor.IsingIII.RealTime.Tube (wickPoint)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel stressComponent wickFactor)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (coefficient)
open ConformalCharge (Generator)
open scoped ContDiff

variable {K : SeparatedKernel Λ} {η : Space} {x : Config 2 n} {z : Position n}
    {i : Fin n} {a d r t : ℝ}

/-- The marked point in coordinates measured from the cut. -/
def anchor (a : ℝ) (u : Point 2) : Fin 3 → ℂ :=
  wickPoint (u - a • UniqueCFT.Radial.axis 0)

theorem anchor_zero (u : Point 2) : anchor 0 u = wickPoint u := by
  simp [anchor]

theorem speed_wick (g : Generator) (a : ℝ) (u : Point 2) (j : Fin 3) (t : ℝ) (y : Place) :
    speed (coefficient g a) (anchor a u) j ![(t:ℂ)*I,(y 0:ℂ),(y 1:ℂ)] =
      (if j = 0 then I else 1) * (ConformalCharge.velocity g (u + Plane.join t y) j : ℂ) := by
  have he : anchor a u + ![(t:ℂ)*I,(y 0:ℂ),(y 1:ℂ)] =
      wickPoint (u + Plane.join t y - ![a,0,0]) := by
    funext k
    cases k using Fin.cases
    · simp [anchor,wickPoint,UniqueCFT.Radial.axis]
      ring
    rename_i k
    rw [Pi.add_apply,show anchor a u k.succ = (u k.succ : ℂ) by
      simp [anchor,wickPoint,UniqueCFT.Radial.axis]]
    simp only [wickPoint,Fin.succ_ne_zero,ite_false,Pi.sub_apply,Pi.add_apply,Plane.join_succ]
    fin_cases k <;> simp
  simp only [speed,he,Polynomial.wick_basis]

private theorem phase (j : Fin 3) :
    (if j = 0 then I else (1:ℂ)) = -I * (wickFactor 0 j)⁻¹ := by
  by_cases hj : j = 0 <;> simp [wickFactor,hj,pow_two,Complex.I_mul_I]

theorem face_holomorphic (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ)
    (c : Fin 10 → ℂ) (p : Fin 3 → ℂ)
    (hm : Slice.Admissible i z r) (hη : HasCompactSupport ⇑η) :
    DifferentiableOn ℂ (face W τ l i η c p z) (Side.offAxis r) := by
  unfold face
  refine DifferentiableOn.fun_sum fun j _ => ?_
  exact (Slice.integral_of_admissible W l (τ 0 j) hm hη (speed_differentiable c p j)).2

/-- The slice may be read from any absolute tube height d below the
whole configuration. The velocity is still measured from a. -/
theorem face_wick (hs : JointSpectralSupport W) (hK : IsContinuation W K)
    (hr : Reads W K) (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ)
    (g : Generator) (a : ℝ) (hm : Slice.Admissible i (wickRotate (Block.future d x)) r)
    (hη : HasCompactSupport ⇑η) (ht : |t| < r) (ht₀ : t ≠ 0) :
    face W τ l i η (coefficient g a) (anchor a (x i)) (wickRotate (Block.future d x)) (t * I) =
      -I * Slab.face (fun u => Flux.physical K τ l x g (x i + u)) η t := by
  have hq : (t:ℂ) * I ∈ Side.offAxis r := ⟨by simpa [norm_mul] using ht,by simpa using ht₀⟩
  let c := coefficient g a
  let p := anchor a (x i)
  let z := wickRotate (Block.future d x)
  let A (j : Fin 3) (y : Place) :=
    (η y : ℂ) * speed c p j ![(t:ℂ)*I,(y 0:ℂ),(y 1:ℂ)] *
      Bridge.kernel W l (τ 0 j) i z (t * I) y
  have hi (j : Fin 3) : Integrable (A j) volume :=
    (Slice.integral_of_admissible W l (τ 0 j) hm hη (speed_differentiable c p j)).1 _ hq
  change (∑ j, ∫ y, A j y) = _
  rw [← integral_finsetSum _ (fun j _ => hi j),Slab.face,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Flux.physical,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold A c p z
  rw [speed_wick,Slice.kernel_eq_of_mem hs hK hr l (τ 0 j) hm ht ht₀,phase,stressComponent]
  ring

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
