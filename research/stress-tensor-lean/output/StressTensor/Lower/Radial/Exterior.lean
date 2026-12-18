module

public import StressTensor.Lower.Radial.Limit
public import StressTensor.Lower.Clear
public import StressTensor.Extraction.Main

/-! The limit of the integrated radial windows on a pair of magnetic
tests. The pair may overlap internally. Its distance from the tensor
window enables projection to the same positive radius throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Shear (predict profile)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (U : Extraction.Window hμ)
    (V : Point 2 → ℝ → Ambient μ) {H : Point 2 → Tensor} {f : Fin 2 → RealTest}

def shrink (r : ℝ) : Tensor →ₗ[ℝ] Ambient μ :=
  (r^3)⁻¹ • (move hcf.1 (-Real.log r)).toLinearMap.comp U.ambient

theorem shrink_apply (r : ℝ) (A : Tensor) :
    shrink hcf U r A = (r^3)⁻¹ • move hcf.1 (-Real.log r) (U.ambient A) := rfl

def target (ρ : ℝ) : Tensor →ₗ[ℝ] Ambient μ where
  toFun A := profile hcf.1 ((U.response hcf).W A) ρ
  map_add' := by
    intro A B
    simp only [profile,map_add,Submodule.coe_add,smul_add]
  map_smul' := by
    intro c A
    simp only [profile,map_smul,Submodule.coe_smul_of_tower,
        RingHom.id_apply,smul_comm (ρ^3)⁻¹ c]

theorem project_sample (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : Magnetic μ Δ) (hf : IsCompactFamily f) (hc : Clear H f ρ)
    (Y : Tensor →ₗ[ℝ] Ambient μ) (x : Point 2) :
    sample hμ ((predict ρ).toLinearMap.comp Y) H (hm.vector (f 0) (f 1)) x =
      sample hμ Y H (hm.vector (f 0) (f 1)) x := by
  by_cases hx : x ∈ tsupport H
  · change ⟪shiftLp hμ x (predict ρ (Y (H x))),_⟫ = ⟪shiftLp hμ x (Y (H x)),_⟫
    rw [← (shiftLp hμ (-x)).inner_map_map (shiftLp hμ x _) _,
      shiftLp_add,neg_add_cancel,shiftLp_zero,
      Shear.predict_inner _ (hc.outside hμ hm hf hx),
      ← (shiftLp hμ (-x)).inner_map_map (shiftLp hμ x _) _,shiftLp_add,
      neg_add_cancel,shiftLp_zero]
  simp only [sample,image_eq_zero_of_notMem_tsupport hx,map_zero,inner_zero_left]

theorem target_sample (hm : Magnetic μ Δ) (hf : IsCompactFamily f) (hc : Clear H f ρ)
    (x : Point 2) :
    sample hμ (target hcf U ρ) H (hm.vector (f 0) (f 1)) x =
      ∫ φ, ((U.response hcf).data V).stress x ρ (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure := by
  simp only [Fin.prod_univ_two]
  rw [← hm.vector_pair]
  by_cases hx : x ∈ tsupport H
  · exact ((U.response hcf).stress_inner V x ρ (H x) (hc.cube hm hf hx)).symm
  simp only [sample,image_eq_zero_of_notMem_tsupport hx,Native.Response.stress_image,
    map_zero,profile,Submodule.coe_zero,smul_zero,inner_zero_left]

theorem exterior (hm : Magnetic μ Δ) (hf : IsCompactFamily f)
    (hH : IsTensorTest H) (hρ : 0 < ρ) (hc : Clear H f ρ) :
    Tendsto (fun r => ∫ x, sample hμ (shrink hcf U r) H (hm.vector (f 0) (f 1)) x)
      (𝓝[>] 0) (𝓝 (∫ x, ∫ φ, ((U.response hcf).data V).stress x ρ (H x) φ *
        (∏ i, φ (f i)) ∂μ.toMeasure)) := by
  let Y (r : ℝ) := (predict ρ).toLinearMap.comp (shrink hcf U r)
  have ht : ∀ A, Tendsto (fun r => Y r A) (𝓝[>] 0) (𝓝 (target hcf U ρ A)) :=
    fun A => U.limit hcf A hρ
  have hl := integral_limit hμ ht hH (hm.vector (f 0) (f 1))
  simp_rw [target_sample hcf U V hm hf hc] at hl
  exact hl.congr fun r => integral_congr_ae
    (Eventually.of_forall (project_sample hμ hm hf hc (shrink hcf U r)))

end StressTensor.Lower.Radial
end
