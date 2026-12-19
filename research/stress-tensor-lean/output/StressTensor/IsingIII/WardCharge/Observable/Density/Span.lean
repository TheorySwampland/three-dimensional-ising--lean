module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
public import StressTensor.KernelScale.Basic
import StressTensor.KernelScale.Unit
import StressTensor.IsingIII.RadialSpin.Odd.Density.Test
import UniqueCFT.Field.Ordered.Definition
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Density of separated magnetic products in the original local field
space. The change to variance units preserves the support of every test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le measurable_eval)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {U : Set (Point 2)}

/-- Actual magnetic products in the region, including the empty product. -/
def testProducts (μ : FieldLaw) (U : Set (Point 2)) : Set (Lp ℝ 2 μ.toMeasure) :=
  {X | ∃ (n : ℕ) (f : Fin n → RealTest), IsCompactFamily f ∧
    (∀ i, tsupport ⇑(f i) ⊆ U) ∧
    (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
    X =ᵐ[μ.toMeasure] fun ω => ∏ i, ω (f i)}

private theorem change_product {c : ℝ} (hc : 0 < c)
    (he : η = μ.map (fun ω => c • ω)) {X : Lp ℝ 2 η.toMeasure}
    (hX : X ∈ testProducts η U) :
    (KernelScale.change hc he).symm X ∈ testProducts μ U := by
  obtain ⟨n, f, hf, hu, hd, hx⟩ := hX
  have ht (i) : tsupport ⇑(c • f i : RealTest) ⊆ tsupport ⇑(f i) :=
    tsupport_smul_subset_right (fun _ => c) ⇑(f i)
  refine ⟨n, fun i => c • f i,
    fun i => (hf i).isCompact.of_isClosed_subset (isClosed_tsupport _) (ht i),
    fun i => (ht i).trans (hu i), fun i j hij => (hd i j hij).mono (ht i) (ht j), ?_⟩
  refine (KernelScale.change_symm_ae hc he X).trans
    (((KernelScale.multiply_preserving he).quasiMeasurePreserving.ae_eq_comp hx).trans ?_)
  exact Eventually.of_forall fun ω => by simp only [Function.comp_apply, smul_apply, map_smul]

/-- The Hilbert space totality criterion applies on any open region,
including an unbounded exterior, in the units of the given field law. -/
theorem testProducts_total (h : IsMagneticCFTLimit ν z μ R Δ) (hU : IsOpen U) :
    KernelScale.space μ U ≤ (Submodule.span ℝ (testProducts μ U)).topologicalClosure := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨c, hc, _, _, hl, _⟩ := KernelScale.realization_in_probe h p
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let η := μ.map (fun ω => c • ω)
  have he : η = μ.map (fun ω => c • ω) := rfl
  have hη : IsSubsequentialScalingLimit ν p a η :=
    hl.isSubsequentialScalingLimit ⟨ha, ht⟩
  let J := KernelScale.change hc he
  intro G hG
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun F hF => ?_
  rw [← J.inner_map_map]
  refine RadialSpin.Odd.Density.of_tests hη hU ?_ (J G) (KernelScale.change_mem hc he hG)
  intro n f hf hu hd
  have hm := UniqueCFT.field_product_memLp hη f
  have hX : J.symm (hm.toLp _) ∈ testProducts μ U :=
    change_product hc he ⟨n, f, hf, hu, hd, hm.coeFn_toLp⟩
  have hz := (Submodule.mem_orthogonal' _ _).mp hF _ (Submodule.subset_span hX)
  rw [← J.inner_map_map, LinearIsometryEquiv.apply_symm_apply] at hz
  rw [← hz, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with ω hω
  rw [Real.inner_apply, hω]

end StressTensor.IsingIII.WardCharge.Observable
end
