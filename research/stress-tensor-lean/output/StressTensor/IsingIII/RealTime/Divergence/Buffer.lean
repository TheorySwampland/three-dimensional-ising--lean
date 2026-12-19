module

public import StressTensor.IsingIII.RadialSpin.Odd.Derivative.Line
public import UniqueCFT.Conformal.Radial.Essential

/-! One unit of radial damping turns an arbitrary sphere vector into
a bounded sample reading. The dilation of the displacement recovers
the exact translated insertion against any exterior test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Divergence

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d b ρ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x v : Point 2} {w : Space μ}

def buffer (d : ℝ) (x : Point 2) (b : ℝ) : Space μ →ₗ[ℝ] Ambient μ where
  toFun u := insertAt hμ hs d (Real.exp d • S hs 1 u) x b
  map_add' u v := by
    simp only [insertAt, map_add, smul_add, Submodule.coe_add]
  map_smul' c u := by
    rw [map_smul, smul_comm (Real.exp d) c]
    simp only [insertAt, Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
    rw [smul_comm _ c]

theorem buffer_apply (d : ℝ) (x : Point 2) (b : ℝ) (u : Space μ) :
    buffer hμ hs d x b u = ((b^d)⁻¹ * Real.exp d) • place hμ hs x b (S hs 1 u).val := by
  change insertAt hμ hs d (Real.exp d • S hs 1 u) x b = _
  rw [insertAt, Submodule.coe_smul_of_tower, map_smul, smul_smul]

theorem buffer_bound (d b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Point 2) (u : Space μ),
      ∀ᵐ ω ∂μ.toMeasure, |buffer hμ hs d x b u ω| ≤ C * ‖u‖ := by
  obtain ⟨K, hK, hk⟩ := S_bound hμ hs one_pos
  let c := (b^d)⁻¹ * Real.exp d
  refine ⟨|c| * K, by positivity, ?_⟩
  intro x u
  let F := (S hs 1 u).val
  have hf : ∀ᵐ ω ∂μ.toMeasure, |move hs (-Real.log b) F ω| ≤ K * ‖u‖ := by
    filter_upwards [move_ae hs (-Real.log b) F,
      (sample_preserving hs (-Real.log b)).quasiMeasurePreserving.ae (hk u)] with ω he hω
    exact (congrArg abs he).trans_le hω
  have hp : ∀ᵐ ω ∂μ.toMeasure, |place hμ hs x b F ω| ≤ K * ‖u‖ := by
    filter_upwards [shift_ae hμ x (move hs (-Real.log b) F),
      (shift_preserving hμ x).quasiMeasurePreserving.ae hf] with ω he hω
    exact (congrArg abs he).trans_le hω
  rw [buffer_apply, mul_assoc]
  filter_upwards [hp, Lp.coeFn_smul c (place hμ hs x b F)] with ω hω he
  change |(c • place hμ hs x b F) ω| ≤ _
  rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

def rate (b : ℝ) := Real.exp 1 * b⁻¹

theorem buffer_field (hw : Mode hcf.1 d w) (x : Point 2)
    (hv : radius (rate b • v) < 1) :
    buffer hμ hcf.1 d x b (fieldAt hμ hcf.1 d w (rate b • v)) =
      insertAt hμ hcf.1 d (fieldAt hμ hcf.1 d w (b⁻¹ • v)) x b := by
  change insertAt hμ hcf.1 d
    (Real.exp d • S hcf.1 1 (fieldAt hμ hcf.1 d w (rate b • v))) x b = _
  rw [fieldAt_scale hμ hcf hw hv zero_le_one, smul_smul, ← Real.exp_add,
    show d + -1 * d = 0 by ring, Real.exp_zero, one_smul, smul_smul, rate, Real.exp_neg,
    inv_mul_cancel_left₀ (Real.exp_pos _).ne']

theorem buffer_pair (hw : Mode hcf.1 d w) (hb : 0 < b) (hρ : 0 < ρ)
    (hh : ρ + radius v ≤ b) (hv : radius (rate b • v) < 1)
    {F : Ambient μ} (hF : F ∈ localSpace μ (outsideAt x b)) :
    ⟪insertAt hμ hcf.1 d w (x+v) ρ, F⟫_ℝ =
      ⟪buffer hμ hcf.1 d x b (fieldAt hμ hcf.1 d w (rate b • v)), F⟫_ℝ := by
  rw [buffer_field hμ hcf hw x hv]
  exact insert_offset hμ hcf hw hb hρ hh hF

end StressTensor.IsingIII.RealTime.Divergence
end
