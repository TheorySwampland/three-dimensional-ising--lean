module

public import StressTensor.Joint.Probe.Product
public import StressTensor.Joint.Fusion.Geometry
import StressTensor.Shear.Cube

/-! Exterior readings of two positive windows may be computed after
projecting each window on its own small local shell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint.Probe

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Submodule
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling
open UniqueCFT.Radial (Ambient localSpace localSpace_mono outsideAt outsideAt_subset
  radius_sub radius_is_norm)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {F H X Y G Z : Ambient μ} {r s Δ : ℝ}
    {U V W : Set (Point 2)} {x e : Point 2}

theorem exchange (hGU : W ⊆ U) (hGV : W ⊆ V)
    (hx : X = (space μ U).starProjection F) (hy : Y = (space μ V).starProjection H)
    (hH : H ∈ localSpace μ U) (hX : X ∈ localSpace μ V) (hc : Capped (μ := μ) X)
    (hz : Z =ᵐ[μ.toMeasure] fun ω => F ω * H ω)
    (hg : G ∈ localSpace μ W) : ⟪G,Z⟫ = ⟪G,packet (μ := μ) X Y⟫ := by
  refine test_bounded ?_ hg
  intro T ht hb
  have hu : packet (μ := μ) T H ∈ space μ U :=
    packet_local hb (localSpace_mono μ hGU ht) hH
  have hv : packet (μ := μ) T X ∈ space μ V :=
    packet_local hb (localSpace_mono μ hGV ht) hX
  calc
    ⟪T,Z⟫ = ⟪packet (μ := μ) T H,F⟫ := by
      rw [L2.inner_def,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hz, packet_ae hb H] with ω hω hp
      rw [Real.inner_apply, Real.inner_apply,hω,hp]
      ring
    _ = ⟪packet (μ := μ) T H,X⟫ := by
      rw [hx,← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hu]
    _ = ⟪packet (μ := μ) T X,H⟫ := by
      rw [L2.inner_def,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [packet_ae hb X,packet_ae hb H] with ω hω hp
      rw [Real.inner_apply,Real.inner_apply,hω,hp]
      ring
    _ = ⟪packet (μ := μ) T X,Y⟫ := by
      rw [hy,← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hv]
    _ = ⟪T,packet (μ := μ) X Y⟫ := by
      rw [L2.inner_def,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [packet_ae hb X,packet_ae hc Y] with ω hω hp
      rw [Real.inner_apply,Real.inner_apply,hω,hp]
      ring

theorem product_ae (hm : Lower.Magnetic μ Δ) {f g : RealTest}
    (hf : F =ᵐ[μ.toMeasure] fun ω => s * ω f)
    (hg : H =ᵐ[μ.toMeasure] fun ω => s * ω g) :
    (s ^ 2 • hm.vector f g : Ambient μ) =ᵐ[μ.toMeasure] fun ω => F ω * H ω := by
  filter_upwards [hf,hg,hm.vector_ae f g,Lp.coeFn_smul (s ^ 2) (hm.vector f g)]
    with ω h₁ h₂ h₃ h₄
  rw [h₄,Pi.smul_apply,smul_eq_mul,h₃,h₁,h₂]
  ring

theorem local_evaluation {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hu : tsupport (f : Point 2 → ℝ) ⊆ U)
    (hF : F =ᵐ[μ.toMeasure] fun ω => s * ω f) : F ∈ localSpace μ U := by
  have hm : Measurable[localField U] (fun ω : TemperedField => s * ω f) :=
    measurable_const.mul (measurable_eval hf hu)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hm.stronglyMeasurable.aestronglyMeasurable.congr hF.symm)

theorem sphere_subset {q : Point 2} (hr : 0 < r) (hq : radius (q - x) = r) :
    outsideAt x (2 * r) ⊆ exterior q (r / 16) := by
  have hw : outsideAt x (2 * r) ⊆ outsideAt q r :=
    outsideAt_subset (by rw [hq,two_mul])
  intro z hz
  have ht : r < radius (z - q) := hw hz
  rw [show z ∈ exterior q (r / 16) ↔ r / 16 < ‖z - q‖ by simp [exterior,dist_eq_norm]]
  linarith only [hr,ht,Shear.radius_bound (z-q)]

theorem ball_subset {q t : Point 2} (hr : 0 < r) (ht : r ≤ dist q t) :
    Metric.ball q (2 * (r / 16)) ⊆ exterior t (r / 16) := by
  intro z hz
  change r / 16 < dist z t
  have hd := dist_triangle q z t
  rw [dist_comm q z] at hd
  linarith only [hr,ht,hd,Metric.mem_ball.mp hz]

theorem unit_length (hr : 0 < r) (he : radius e = 1) : radius (r • e) = r := by
  rw [radius_is_norm,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    ← radius_is_norm, he, mul_one]

end StressTensor.Joint.Probe
end
