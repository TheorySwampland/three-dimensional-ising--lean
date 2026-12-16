module

public import UniqueCFT.Lattice.Curve.Inversion
public import UniqueCFT.Geometry.Kelvin.Curvature

/-! Simultaneous choice of the pole and a neighborhood of the
crossings. The missing pole of the punctured image has no effect on
the transformed quadratic estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Filter Set
open scoped Topology

variable {B : Set ℂ} {q p n e : ℂ} {K b l : ℝ}

theorem QuadraticAt.punctured_convex (h : QuadraticAt B p n K)
    (he : ‖e‖ = 1) (hb : 0 < b) (hb' : b ≤ 1) (ht : b ≤ dot n (-e))
    (hl : 0 < l) (hk : 8*K*l < b) (hp : ‖p-q‖ ≤ b*l/4) :
    ConvexAt (punctured (q-l • e) B)
      (inv (p-(q-l • e))) (reflected (p-(q-l • e)) n) := by
  have ha := (pole_bound h.unit h.nonneg he hb hb' ht hl hk hp).1
  have hi : inv (p-(q-l • e)) ≠ 0 := fun h =>
    ha (involutive.injective (h.trans inv_zero.symm))
  refine (h.convex_inversion he hb hb' ht hl hk hp).congr ?_
  filter_upwards [eventually_ne_nhds hi] with z hz
  exact ⟨fun hu => ⟨hz,hu⟩,fun hu => hu.2⟩

end UniqueCFT.Geometry.Kelvin
end
