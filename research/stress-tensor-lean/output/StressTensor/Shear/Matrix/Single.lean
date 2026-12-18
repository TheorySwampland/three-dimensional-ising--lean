module

public import StressTensor.Shear.Matrix.Context
public import StressTensor.Shear.Matrix.Scale
public import StressTensor.RadialAnalytic.Packet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Resolving one moving magnetic insertion into a fixed exterior
functional and a translated state on the unit sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ b r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x y m : Space μ} {l : List (Point 2)} {z v : Point 2} {A F : Ambient μ}

def emit (z : Point 2) (b : ℝ) : Space μ →L[ℝ] Ambient μ :=
  (place hμ hs z b).toContinuousLinearMap.comp (sphere μ).subtypeL

def read (z : Point 2) (b : ℝ) (F : Ambient μ) : Space μ →L[ℝ] ℝ :=
  (innerSL ℝ F).comp (emit hμ hs z b)

theorem read_apply (z : Point 2) (b : ℝ) (F : Ambient μ) (w : Space μ) :
    read hμ hs z b F w = ⟪place hμ hs z b w.val,F⟫ :=
  real_inner_comm (place hμ hs z b w.val) F

theorem read_vacuum (z : Point 2) (b : ℝ) (F : Ambient μ) :
    read hμ hs z b F (vacuum μ) = ∫ ω, F ω ∂μ.toMeasure := by
  rw [read_apply,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vacuum_place hμ hs z b] with ω hω
  rw [Real.inner_apply,hω,one_mul]

include hμ hcf in
theorem project_pair (hb : 0 < b) (hi : A ∈ localSpace μ (insideAt z b))
    (ho : F ∈ localSpace μ (outsideAt z b)) :
    ⟪A,F⟫ = ⟪(sphereAt μ z b).starProjection A,F⟫ := by
  rw [separation_at hμ hcf z hb A hi F ho,← inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr ((sphereAt μ z b).starProjection_apply_mem A)]

theorem shifted_inside (hm : Space μ) (hr : 0 < r) (hh : r + radius v ≤ b)
    (z : Point 2) : point hμ hs hm (z+v) r ∈ localSpace μ (insideAt z b) :=
  localSpace_mono μ (insideAt_subset (by rwa [add_sub_cancel_left]))
    (point_inside hμ hs hm (z+v) hr)

theorem mapped_point (hm : Mode hcf.1 Δ m) (hb : 0 < b)
    (hr : 0 < r) (hh : r + radius v ≤ b) (ho : F ∈ localSpace μ (outsideAt z b)) :
    ⟪point hμ hcf.1 m (z+v) r,F⟫ =
      read hμ hcf.1 z b F ((b^Δ)⁻¹ • fieldAt hμ hcf.1 Δ m (b⁻¹ • v)) := by
  have hv : b⁻¹*r + radius (b⁻¹ • v) ≤ 1 := by
    rw [radius_scale (inv_pos.mpr hb),← mul_add,inv_mul_le_iff₀ hb,mul_one]
    exact hh
  have he := RadialAnalytic.point_project hμ hcf hm hb (mul_pos (inv_pos.mpr hb) hr) hv z
  rw [smul_inv_smul₀ hb.ne',mul_inv_cancel_left₀ hb.ne'] at he
  rw [project_pair hμ hcf hb (shifted_inside hμ hcf.1 m hr hh z) ho,he,
    read_apply,Submodule.coe_smul_of_tower,map_smul]

theorem single (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hm : Mode hcf.1 Δ m)
    (l : List (Point 2)) (hz : z ≠ 0) (hz' : z ∉ l) :
    ∃ b : ℝ, 0 < b ∧ ∃ H : Space μ →L[ℝ] ℝ, ∀ v : Point 2, radius v < b →
      matrix hμ hcf.1 x y m ((z+v)::l) =
        H ((b^Δ)⁻¹ • fieldAt hμ hcf.1 Δ m (b⁻¹ • v)) := by
  have hd : Disjoint (insert 0 l.toFinset) ({z} : Finset (Point 2)) := by
    simp [hz,hz']
  obtain ⟨b,F,h⟩ := context hμ hcf hx hy hm hd
  refine ⟨b,h.pos,read hμ hcf.1 z b F,?_⟩
  intro v hv
  let r := b - radius v
  have hr : 0 < r := sub_pos.mpr hv
  have hh : r + radius v ≤ b := le_of_eq (sub_add_cancel _ _)
  have hp : Placed {z} [z+v].toFinset b r := by
    refine ⟨hr,?_,?_⟩
    · simp [hh]
    simp
  have he := h.eval [z+v] hp
  simp at he
  rw [he,← mapped_point hμ hcf hm h.pos hr hh (h.away z (Finset.mem_singleton_self _)),
    L2.inner_def]
  simp only [Real.inner_apply]

end StressTensor.Shear.Element
end
