module

public import StressTensor.IsingIII.DoubleCone.Prefix.Scalar
public import StressTensor.IsingIII.DoubleCone.ComplexChart.Main
public import StressTensor.IsingIII.RealTime.Tensor
import StressTensor.Sampling

/-! Contraction of the Euclidean stress slot in the ordered word.
The two lower-index phases are applied before summing over the frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Prefix

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector)
open StressTensor.IsingIII.RealTime (Source)
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint imagPart wickPoint)
open ComplexChart (wick)
open scoped InnerProductSpace Topology ContDiff

variable {l n k m : ℕ} {Y : Config 2 l} {X : Config 2 n} {z : ComplexConfig 2 n}
    {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh a}

open RealTime (component phase)
open ComplexChart (factorC scaleC LC)
variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)

open Matrix
open RealTime (Index)
open ComplexChart (scaleC_wick phase_component)
variable {U : Config 2 (n+1)}

theorem ordered_tail (hu : Ordered U) : Ordered (fun i : Fin n => U i.succ) :=
  ⟨fun i => hu.1 i.succ, fun _ _ hij => hu.2 (Fin.succ_lt_succ_iff.mpr hij)⟩

theorem stress_separated (hy : Ordered Y) (hu : Ordered U) :
    IsSeparated ![U 0] (Fin.append (negative Y) (fun i : Fin n => U i.succ)) := by
  refine separated_iff.mpr ⟨Function.injective_of_subsingleton _,
    append_distinct hy (ordered_tail hu), ?_⟩
  intro i
  fin_cases i
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · rw [Fin.append_left]
    exact fun he => ((negative_lt hy j).trans (hu.1 0)).ne' (congrFun he 0)
  · rw [Fin.append_right]
    exact fun he => (hu.2 (Fin.succ_pos j)).ne (congrFun he 0)

private def slot (K : MixedKernel) (x : Point 2) (Z : Config 2 m) : Tensor →ₗ[ℝ] ℝ :=
  (K 1 m ![x] Z).toLinearMap ![0] 0

private theorem slot_apply (K : MixedKernel) (x : Point 2) (Z : Config 2 m) (A : Tensor) :
    slot K x Z A = K 1 m ![x] Z ![A] := by
  rw [slot, MultilinearMap.toLinearMap_apply]
  congr 1
  funext i
  fin_cases i
  simp

theorem component_expansion (K : MixedKernel) (x : Point 2) (Z : Config 2 m) (A : Tensor) :
    K 1 m ![x] Z ![A] = ∑ i, ∑ j, A i j * K 1 m ![x] Z ![component i j] := by
  conv => lhs; rw [← slot_apply, matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (A i j) = A i j • component i j from by
    rw [component, smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, slot_apply]

def frame (u : PointC) (v w : Index) : ℂ := LC u w.1 v.1 * LC u w.2 v.2

theorem frame_wick (x : Point 2) (v w : Index) :
    frame (wick x) v w * phase w.1 w.2 = phase v.1 v.2 *
      ((transform (euclideanFrame x) (component v.1 v.2) w.1 w.2 : ℝ) : ℂ) :=
  phase_component x w.1 w.2 v.1 v.2

theorem frame_contract (K : MixedKernel) (x : Point 2) (Z : Config 2 m) (v : Index) :
    phase v.1 v.2 *
      (K 1 m ![h x] Z ![transform (euclideanFrame x) (component v.1 v.2)] : ℂ) =
      ∑ w : Index, frame (wick x) v w *
        (phase w.1 w.2 * (K 1 m ![h x] Z ![component w.1 w.2] : ℂ)) := by
  rw [component_expansion, Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· * _) (frame_wick x v (i,j)).symm

#check @ordered_tail
#print axioms ordered_tail
#check @stress_separated
#print axioms stress_separated
#check @component_expansion
#print axioms component_expansion
#check @frame
#print axioms frame
#check @frame_wick
#print axioms frame_wick
#check @frame_contract
#print axioms frame_contract

end StressTensor.IsingIII.DoubleCone.Prefix
end
