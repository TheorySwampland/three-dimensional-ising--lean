module

public import StressTensor.Sampling
public import StressTensor.Template
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward

/-! Exact trace cancellation holds inside the expectation before testing
or taking any limits. It is unaffected by coincident magnetic supports. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {T : StressInsertion} {k m : ℕ}

theorem lattice_transpose (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) (i : Fin k) :
    latticeMoment ν z ℓ a p q (Function.update A i (A i).transpose) =
      latticeMoment ν z ℓ a p q A := by
  unfold latticeMoment
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  apply congrArg (· * (∏ j, (z a : ℝ) * spinValue σ (q j)))
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [Function.update_self, contract_transpose]
  rw [Function.update_of_ne h]

theorem lattice_trace (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) (i : Fin k) :
    latticeMoment ν z ℓ a p q (Function.update A i 1) = 0 := by
  unfold latticeMoment
  refine integral_eq_zero_of_ae (Eventually.of_forall fun σ => ?_)
  apply mul_eq_zero_of_left
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [Function.update_self, contract_one, tensor_trace, zero_div])

theorem symmetric_traceless (h : HasSeparatedLimit ν z ℓ K) : IsSymmetricTraceless K := by
  intro k m x y hs A i
  have ht (B : Fin k → Tensor) := h k m x y hs B (sample x) (sample y)
    (fun _ ha => ⟨nearest x ha, nearest y ha⟩)
  constructor
  · exact tendsto_nhds_unique
      ((ht _).congr fun a => lattice_transpose ν z ℓ a (sample x a) (sample y a) A i) (ht A)
  · exact tendsto_nhds_unique
      ((ht _).congr fun a => lattice_trace ν z ℓ a (sample x a) (sample y a) A i) tendsto_const_nhds

theorem scalar_test (ρ : RealTest) (hρ : HasCompactSupport (ρ : Point 2 → ℝ)) :
    IsTensorTest (fun x => ρ x • (1 : Tensor)) := by
  refine ⟨hρ.smul_right (f' := fun _ => (1 : Tensor)), ?_, ?_⟩
  · intro x
    show (ρ x • (1 : Tensor)).transpose = _
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  · intro i j
    exact (ρ.smooth _).mul (contDiff_const (c := (1 : Tensor) i j))

theorem smeared_trace (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (ρ : Point 2 → ℝ) (f : Fin m → RealTest) :
    smearedMoment ν z ℓ a (fun x => ρ x • (1 : Tensor)) f = 0 := by
  simp only [smearedMoment, contract_trace_part, zero_mul, integral_zero, tsum_zero]

theorem smear_traceless_part (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (H : Point 2 → Tensor) (f : Fin m → RealTest) :
    smearedMoment ν z ℓ a (fun x => H x - ((H x).trace / 3) • (1 : Tensor)) f =
      smearedMoment ν z ℓ a H f := by
  simp only [smearedMoment, contract_traceless_part]

theorem traceless_with_contacts (h : HasSmearedLimit ν z ℓ T) : IsTracelessWithContacts T := by
  intro m f hf ρ hρ
  exact tendsto_nhds_unique
    ((h m f hf _ (scalar_test ρ hρ)).congr fun a => smeared_trace ν z ℓ a ρ f)
    tendsto_const_nhds

end StressTensor
end
