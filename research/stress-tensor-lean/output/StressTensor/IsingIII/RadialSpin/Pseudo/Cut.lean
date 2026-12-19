module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Basic

/-! The positive third-level section is a closed cone. Its defining
inequalities are tested against the original weighted exterior words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open UniqueCFT.Radial UniqueCFT.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ}

/-- Each exterior test defines a closed half-space on the sphere. -/
theorem positive_closed (r : Realization ν p b μ) (Δ : ℝ) :
    IsClosed {x : Space μ | Cone.Positive r Δ x.val} := by
  simp only [Cone.Positive, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_subtypeVal.inner continuous_const)

private theorem third_sub (hx : Third hμ hcf x) (hy : Third hμ hcf y) :
    Third hμ hcf (x - y) := by
  refine ⟨⟨?_, ?_, ?_⟩, Shear.mode_sub hx.2 hy.2⟩
  · rw [UniqueCFT.Radial.Even, map_sub, show spin hμ x = x from hx.1.even,
      show spin hμ y = y from hy.1.even]
  · rw [map_sub, hx.1.first, hy.1.first, neg_sub_neg, neg_sub]
  · rw [map_sub, hx.1.second, hy.1.second, neg_sub_neg, neg_sub]

private theorem third_smul (hx : Third hμ hcf x) (c : ℝ) :
    Third hμ hcf (c • x) := by
  refine ⟨⟨?_, ?_, ?_⟩, Shear.mode_smul hx.2 c⟩
  · rw [UniqueCFT.Radial.Even, map_smul, show spin hμ x = x from hx.1.even]
  · rw [map_smul, hx.1.first, smul_neg]
  · rw [map_smul, hx.1.second, smul_neg]

variable (hμ hcf)

private theorem third_closed : IsClosed {x | Third hμ hcf x} := by
  have he : {x | Third hμ hcf x} =
      {x | spin hμ x = x} ∩ {x | reflect hμ (axis 0) x = -x} ∩
      {x | reflect hμ (axis 1) x = -x} ∩ (level hcf.1 3 : Set (Space μ)) := by
    ext x
    exact ⟨fun h => ⟨⟨⟨h.1.even, h.1.first⟩, h.1.second⟩, (mem_level_iff hμ hcf).mpr h.2⟩,
      fun ⟨⟨⟨u, v⟩, w⟩, m⟩ => ⟨⟨u, v, w⟩, (mem_level_iff hμ hcf).mp m⟩⟩
  have := finite_level hμ hcf.1 3
  rw [he]
  exact (((isClosed_eq (spin hμ).continuous continuous_id).inter
    (isClosed_eq (reflect hμ (axis 0)).continuous continuous_id.neg)).inter
    (isClosed_eq (reflect hμ (axis 1)).continuous continuous_id.neg)).inter
    (level hcf.1 3).isClosed_of_finiteDimensional

/-- The cut uses only spin reversal and the first two coordinate mirrors. -/
theorem cut (r : Realization ν p b μ) :
    Cone.Cut (Third hμ hcf) (sectionCone hμ hcf r) := by
  have hz : Third hμ hcf 0 := by
    refine ⟨?_, (Cone.lowest_zero hμ hcf).2⟩
    constructor <;> simp [UniqueCFT.Radial.Even]
  refine ⟨fun hx hy => third_sub hx hy, fun hx c => third_smul hx c, fun hx => hx.1,
    ⟨hz, ?_⟩, ?_, ?_, (third_closed hμ hcf).inter (positive_closed r Δ)⟩
  · intro w _ _
    change 0 ≤ ⟪(0 : Ambient μ), w⟫
    rw [inner_zero_left]
  · intro u v hu hv
    refine ⟨?_, Cone.Positive.add hu.2 hv.2⟩
    simpa only [zero_sub, sub_neg_eq_add] using third_sub hu.1 (third_sub hz hv.1)
  · intro u hu c hc
    exact ⟨third_smul hu.1 c, Cone.Positive.smul hu.2 hc⟩

end StressTensor.IsingIII.RadialSpin.Pseudo
end
