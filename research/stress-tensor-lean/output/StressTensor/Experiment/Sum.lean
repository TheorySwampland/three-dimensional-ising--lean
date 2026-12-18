module

public import StressTensor.Experiment.Basic
import StressTensor.Bump.Uniform.Lattice
import StressTensor.Agreement.Expansion

/-! Linearity of the finite lattice experiment in its tensor window.
No separation of supports or limiting assumption is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {m n : ℕ} {f : Fin m → RealTest} {a : ℝ} {G H : Point 2 → Tensor}
    (ν : CriticalState) (z : ℝ → NormalizationFactor) (hf : IsCompactFamily f)
    (s : ℕ) (M : ℝ) (ha : 0 < a)

include hf ha in
theorem raw_integrable (o : Site) (A : Tensor) :
    Integrable (fun σ => shiftReading o (Affine.fixed ν s M A) σ *
      Unit.magnetic z f a⁻¹ σ) ν.val.toMeasure := by
  have hc : Continuous (shiftReading o (Affine.fixed ν s M A)) := by
    obtain ⟨g,he⟩ := ((Affine.fixed_local ν s M A).shift o).exists_test
    rw [he]
    exact (continuous_of_discreteTopology (f := g)).comp
      (continuous_pi fun i => continuous_apply i.val)
  have hm : Continuous (Unit.magnetic z f a⁻¹) := by
    unfold Unit.magnetic
    simp only [inv_inv]
    exact Bump.Uniform.magnetic_continuous z ha hf
  exact (hc.mul hm).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The actual shifted expectation, linear before summing over the lattice. -/
def rawSite (hf : IsCompactFamily f) (s : ℕ) (M : ℝ) (ha : 0 < a) (o : Site) :
    Tensor →ₗ[ℝ] ℝ where
  toFun A := ∫ σ, shiftReading o (Affine.fixed ν s M A) σ *
    Unit.magnetic z f a⁻¹ σ ∂ν.val.toMeasure
  map_add' A B := by
    rw [Affine.fixed_add]
    simp only [shiftReading, Pi.add_apply, add_mul]
    exact integral_add (raw_integrable ν z hf s M ha o A) (raw_integrable ν z hf s M ha o B)
  map_smul' c A := by
    rw [Affine.fixed_smul]
    simp only [shiftReading, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, integral_const_mul]

include hf ha in
theorem raw_sites (H : Point 2 → Tensor) :
    raw ν z H f s M a = ∑' o : Site, rawSite ν z hf s M ha o (H (latticePoint a o)) := rfl

theorem raw_summable (hH : IsTensorTest H) :
    Summable (fun o : Site => rawSite ν z hf s M ha o (H (latticePoint a o))) := by
  obtain ⟨S,hS⟩ := Agreement.finite_tensor ha hH
  exact summable_of_ne_finset_zero (s := S) fun i hi => by rw [hS i hi, map_zero]

include hf ha

theorem raw_finsetSum {ι : Type*} (I : Finset ι) (F : ι → Point 2 → Tensor)
    (hF : ∀ i ∈ I, IsTensorTest (F i)) :
    raw ν z (∑ i ∈ I, F i) f s M a = ∑ i ∈ I, raw ν z (F i) f s M a := by
  simp only [raw_sites ν z hf s M ha, Finset.sum_apply, map_sum]
  exact Summable.tsum_finsetSum (f := fun i o => rawSite ν z hf s M ha o (F i (latticePoint a o)))
    (fun i hi => raw_summable ν z hf s M ha (hF i hi))

theorem raw_sum (F : Fin n → Point 2 → Tensor) (hF : ∀ i, IsTensorTest (F i)) :
    raw ν z (∑ i, F i) f s M a = ∑ i, raw ν z (F i) f s M a :=
  raw_finsetSum ν z hf s M ha Finset.univ F (fun i _ => hF i)

theorem raw_add (hG : IsTensorTest G) (hH : IsTensorTest H) :
    raw ν z (G + H) f s M a = raw ν z G f s M a + raw ν z H f s M a := by
  simp only [raw_sites ν z hf s M ha, Pi.add_apply, map_add]
  exact (raw_summable ν z hf s M ha hG).tsum_add (raw_summable ν z hf s M ha hH)

theorem raw_smul (H : Point 2 → Tensor) (c : ℝ) :
    raw ν z (c • H) f s M a = c * raw ν z H f s M a := by
  simp only [raw_sites ν z hf s M ha, Pi.smul_apply, map_smul, smul_eq_mul, tsum_mul_left]

theorem raw_sub (hG : IsTensorTest G) (hH : IsTensorTest H) (c : ℝ) :
    raw ν z (G - c • H) f s M a = raw ν z G f s M a - c * raw ν z H f s M a := by
  simp only [raw_sites ν z hf s M ha, Pi.sub_apply, map_sub, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [(raw_summable ν z hf s M ha hG).tsum_sub ((raw_summable ν z hf s M ha hH).mul_left c),
    tsum_mul_left]

end StressTensor.Experiment
end
