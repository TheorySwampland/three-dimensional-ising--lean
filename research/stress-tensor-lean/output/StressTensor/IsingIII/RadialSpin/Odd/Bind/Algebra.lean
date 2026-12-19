module

public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Basic
public import UniqueCFT.Conformal.Radial.ProductPole

/-! Linearity of the insertion and continuous bilinearity of its two tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {U V : Ambient μ}

theorem bounded_add (hU : Bounded U) (hV : Bounded V) : Bounded (U + V) := by
  obtain ⟨B, hB⟩ := hU
  obtain ⟨C, hC⟩ := hV
  refine ⟨B + C, ?_⟩
  filter_upwards [Lp.coeFn_add U V, hB, hC] with ω he h₁ h₂
  rw [he, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem bounded_neg (hU : Bounded U) : Bounded (-U) := by
  simpa only [neg_one_smul] using hU.smul (-1)

theorem bounded_sub (hU : Bounded U) (hV : Bounded V) : Bounded (U - V) := by
  rw [sub_eq_add_neg]
  exact bounded_add hU (bounded_neg hV)

theorem bind_add_left (hU : Bounded U) (hV : Bounded V) (F G : Ambient μ) :
    bind (U + V) F G = bind U F G + bind V F G := by
  unfold bind
  rw [← inner_add_left]
  congr 1
  apply Lp.ext
  filter_upwards [Joint.Probe.packet_ae (μ := μ) (F := U + V) (bounded_add hU hV) F,
    Lp.coeFn_add U V, Lp.coeFn_add (Joint.Probe.packet (μ := μ) U F) (Joint.Probe.packet (μ := μ) V F),
    Joint.Probe.packet_ae (μ := μ) (F := U) hU F, Joint.Probe.packet_ae (μ := μ) (F := V) hV F]
    with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, Pi.add_apply, Pi.add_apply, h₄, h₅, add_mul]

theorem bind_smul_left (hU : Bounded U) (c : ℝ) (F G : Ambient μ) :
    bind (c • U) F G = c * bind U F G := by
  unfold bind
  rw [← real_inner_smul_left]
  congr 1
  apply Lp.ext
  filter_upwards [Joint.Probe.packet_ae (μ := μ) (F := c • U) (hU.smul c) F,
    Lp.coeFn_smul c U, Lp.coeFn_smul c (Joint.Probe.packet (μ := μ) U F),
    Joint.Probe.packet_ae (μ := μ) (F := U) hU F] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem bind_neg_left (hU : Bounded U) (F G : Ambient μ) :
    bind (-U) F G = -bind U F G := by
  simpa only [neg_one_smul, neg_one_mul] using bind_smul_left hU (-1) F G

theorem bind_sub_left (hU : Bounded U) (hV : Bounded V) (F G : Ambient μ) :
    bind (U - V) F G = bind U F G - bind V F G := by
  rw [sub_eq_add_neg, bind_add_left hU (bounded_neg hV), bind_neg_left hV, sub_eq_add_neg]

theorem bind_add_right (U F G G' : Ambient μ) :
    bind U F (G + G') = bind U F G + bind U F G' :=
  inner_add_right _ _ _

theorem bind_smul_right (c : ℝ) (U F G : Ambient μ) :
    bind U F (c • G) = c * bind U F G :=
  real_inner_smul_right _ _ c

theorem bind_neg_right (U F G : Ambient μ) :
    bind U F (-G) = -bind U F G :=
  inner_neg_right _ _

theorem bind_sub_right (U F G G' : Ambient μ) :
    bind U F (G - G') = bind U F G - bind U F G' :=
  inner_sub_right _ _ _

theorem bind_add_middle (hU : Bounded U) (F F' G : Ambient μ) :
    bind U (F + F') G = bind U F G + bind U F' G := by
  rw [bind_swap hU, bind_add_right, bind_swap hU G F, bind_swap hU G F']

theorem bind_smul_middle (hU : Bounded U) (c : ℝ) (F G : Ambient μ) :
    bind U (c • F) G = c * bind U F G := by
  rw [bind_swap hU, bind_smul_right, bind_swap hU G F]

theorem bind_neg_middle (hU : Bounded U) (F G : Ambient μ) :
    bind U (-F) G = -bind U F G := by
  rw [bind_swap hU, bind_neg_right, bind_swap hU G F]

theorem bind_sub_middle (hU : Bounded U) (F F' G : Ambient μ) :
    bind U (F - F') G = bind U F G - bind U F' G := by
  rw [bind_swap hU, bind_sub_right, bind_swap hU G F, bind_swap hU G F']

theorem bind_abs_le {C : ℝ} (hC : ∀ᵐ ω ∂μ.toMeasure, |U ω| ≤ C) (F G : Ambient μ) :
    |bind U F G| ≤ C * ‖F‖ * ‖G‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (RadialAnalytic.packet_norm (μ := μ) (F := U) hC F) (norm_nonneg _))

/-- The two test readings vary freely in the ambient Hilbert space. -/
def bindMap (hU : Bounded U) : Ambient μ →L[ℝ] Ambient μ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (Classical.choose (RadialAnalytic.packet_map (μ := μ) (F := U) hU))

theorem bindMap_apply (hU : Bounded U) (F G : Ambient μ) :
    bindMap hU F G = bind U F G := by
  rw [bindMap, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Classical.choose_spec (RadialAnalytic.packet_map (μ := μ) (F := U) hU)]
  rfl

theorem bind_continuous (hU : Bounded U) :
    Continuous (fun z : Ambient μ × Ambient μ => bind U z.1 z.2) := by
  simpa only [Function.comp_apply, bindMap_apply] using
    (((bindMap hU).continuous.comp continuous_fst).clm_apply continuous_snd)

end StressTensor.IsingIII.RadialSpin.Odd
end
