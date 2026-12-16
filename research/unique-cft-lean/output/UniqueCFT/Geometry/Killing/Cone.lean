module

public import UniqueCFT.Geometry.Killing.Alternating
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Algebra.Order.Field

/-! A neighborhood of one ray, truncated at an arbitrary finite radius,
contains a translate of every finite configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Killing

open Filter
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V} {e : V}

/-- Translate along the central axis. A different threshold for each
fixed offset is sufficient because the configuration is finite. -/
theorem thick_of_ray (h : ∀ x : V, ∀ᶠ r : ℝ in atTop, r • e + x ∈ C) : Thick C := by
  intro F hF
  have hu : ∀ᶠ r : ℝ in atTop, ∀ x ∈ F, r • e + x ∈ C :=
    hF.eventually_all.mpr fun x _ => h x
  obtain ⟨r, hr⟩ := hu.exists
  exact ⟨r • e, hr⟩

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]

/-- Large displacements in an open cone suffice. Scalar length and
direction may vary jointly. -/
theorem thick_of_cone (h : ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝 e, p.1 • p.2 ∈ C) :
    Thick C := by
  refine thick_of_ray (e := e) fun x => ?_
  have hv : Tendsto (fun r : ℝ => e + r⁻¹ • x) atTop (𝓝 e) := by
    simpa using ((show Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).smul_const x).const_add e
  filter_upwards [(tendsto_id.prodMk hv).eventually h, eventually_gt_atTop (0 : ℝ)]
    with r hr hr'
  simpa only [id_eq, smul_add, smul_inv_smul₀ hr'.ne'] using hr

end UniqueCFT.Geometry.Killing
end
