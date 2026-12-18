module

public import StressTensor.Shear.Matrix.Collision
import Mathlib.Tactic.Ring

/-! Two disjoint spherical records can be tested jointly against the
same bounded exterior observable. Inserting the vacuum at either end
is multiplication by the constant one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint.Probe
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ b r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x y m : Space μ} {z w v : Point 2} {F G : Ambient μ}

/-- This does not require boundedness of either incoming state. -/
theorem bilinear (hF : Bounded F) (z w : Point 2) (b : ℝ) :
    ∃ H : Space μ →L[ℝ] Space μ →L[ℝ] ℝ, ∀ X Y : Space μ,
      H X Y = ⟪place hμ hs z b X.val,packet (μ := μ) F (place hμ hs w b Y.val)⟫ := by
  obtain ⟨L,hL⟩ := RadialAnalytic.packet_map hF
  let B : Ambient μ →L[ℝ] Ambient μ →L[ℝ] ℝ := innerSL ℝ
  refine ⟨B.bilinearComp (emit hμ hs z b) (L.comp (emit hμ hs w b)),fun X Y => ?_⟩
  rw [← hL]
  rfl

theorem packet_vacuum (hF : Bounded F) (z : Point 2) (b : ℝ) (G : Ambient μ) :
    ⟪place hμ hs z b (vacuum μ).val,packet (μ := μ) F G⟫ = ⟪G,F⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vacuum_place hμ hs z b,packet_ae hF G] with ω he hω
  rw [Real.inner_apply,Real.inner_apply,he,hω,one_mul,mul_comm]

theorem opposing (hs : IsScaleCovariant μ Δ) (hb : 0 < b) (hzw : b+b ≤ radius (z-w))
    (X : Space μ) : place hμ hs z b X.val ∈ localSpace μ (outsideAt w b) :=
  localSpace_mono μ (separated_ball (by rwa [radius_sub]))
    (place_inside hμ hs z hb (below_inside μ X.property))

theorem insert_second (hm : Mode hcf.1 Δ m) (hb : 0 < b)
    (hzw : b+b ≤ radius (z-w)) (hs : 0 < s) (hv : s + radius v ≤ b)
    (hF : Bounded F) (ho : F ∈ localSpace μ (outsideAt w b)) (X : Space μ) :
    ⟪place hμ hcf.1 z b X.val,packet (μ := μ) F (point hμ hcf.1 m (w+v) s)⟫ =
      ⟪place hμ hcf.1 z b X.val,packet (μ := μ) F (place hμ hcf.1 w b
        ((b^Δ)⁻¹ • fieldAt hμ hcf.1 Δ m (b⁻¹ • v)).val)⟫ := by
  rw [RadialAnalytic.packet_adjoint hF,RadialAnalytic.packet_adjoint hF
    (place hμ hcf.1 w b _) (place hμ hcf.1 z b _)]
  rw [mapped_point hμ hcf hm hb hs hv
    (packet_local hF ho (opposing hμ hcf.1 hb hzw X)),read_apply]

theorem opposed_packet (m : Space μ) (hzw : b+b ≤ radius (z-w))
    (hs : 0 < s) (hv : s + radius v ≤ b) (hF : Bounded F)
    (ho : F ∈ localSpace μ (outsideAt z b)) :
    packet (μ := μ) F (point hμ hcf.1 m (w+v) s) ∈ localSpace μ (outsideAt z b) :=
  packet_local hF ho (localSpace_mono μ (separated_ball hzw) (shifted_inside hμ hcf.1 m hs hv w))

end StressTensor.Shear.Element
end
