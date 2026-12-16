module

public import UniqueCFT.Lattice.Curve.CrossingReading
public import UniqueCFT.Lattice.Curve.CrossingEdge
public import UniqueCFT.Lattice.Curve.InversionSeam

/-! Only the images of actual free-interface crossings require local
disk estimates. The remaining level set is covered by the interior
condition and its finite-variation seams. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.CrossingScale

open Set Metric Narrow Geometry.Kelvin

variable {U W V : Set ℂ} {l κ b K ρ : ℝ} {q p e : ℂ}
    (g : CrossingScale l κ b K ρ) (h : RelativeData U W V q e l κ b K ρ)

def inside (q e : ℂ) (A : Set ℂ) := g.image q e (A ∩ g.region q e)
def probeSet (q e : ℂ) (V : Set ℂ) := g.image q e (V ∩ ball q ρ)
def outside (q e : ℂ) := g.image q e (closure (g.region q e))ᶜ

include h

theorem crossing_clear (hp : p ∈ g.crossings U V q e) :
    g.cut q e p ∉ closure (g.inside q e W ∪ g.probeSet q e V ∪ g.outside q e) := by
  have he := h.into.unit
  have hG := g.wall_inside he hp.2.ge
  have hm : p - g.center q e ≠ 0 := sub_ne_zero.mpr fun hh =>
    g.point_bound q he (hh ▸ subset_closure hG)
  have hy : g.cut q e p ≠ 0 := fun hh =>
    hm (involutive.injective (hh.trans inv_zero.symm))
  have hx : g.reading q e (g.cut q e p) = 0 := by
    rw [g.reading_eq q e hy,g.point_cut]
    exact hp.2
  rw [closure_union,closure_union]
  rintro ((hw|hu)|hv)
  · have hc : g.point q e (g.cut q e p) ∈ closure W :=
      closure_mono inter_subset_left (punctured_limit hy hw)
    rw [g.point_cut] at hc
    exact (g.crossing_normal h hp).1 hc
  · exact (g.reading_positive he hu).ne hx.symm
  exact (g.reading_negative he hv).ne hx

theorem crossing_set :
    ∃ Γ : Set ℂ, CurveCover Γ ∧ ∀ z ∈ closure (g.inside q e U), g.reading q e z = 0 →
      z ∈ interior (g.inside q e W ∪ (g.probeSet q e V ∪ g.inside q e U) ∪ Γ) ∨
        ∃ p ∈ g.crossings U V q e, z = g.cut q e p := by
  have he := h.into.unit
  obtain ⟨Γ,hΓ,hseam⟩ := punctured_seam h.partition axialTube.open_set
    (axialTube.bounded q he g.r g.d) (axialTube.cover q he g.radius.le g.d) (g.point_bound q he)
  refine ⟨Γ,hΓ,?_⟩
  intro z hz hzero
  have hn : z ≠ 0 := by
    rintro rfl
    simp only [reading,pull,↓reduceIte,neg_eq_zero] at hzero
    exact g.length.ne hzero.symm
  rw [g.reading_eq q e hn] at hzero
  by_cases hv : g.point q e z ∈ closure V
  · have hu : g.point q e z ∈ closure U :=
      closure_mono inter_subset_left (punctured_limit hn hz)
    exact .inr ⟨g.point q e z,⟨⟨hu,hv⟩,hzero⟩,(g.cut_point q e z).symm⟩
  exact .inl (interior_mono (union_subset_union
    (union_subset_union Subset.rfl subset_union_right) Subset.rfl)
    (hseam z hz hn (g.wall_inside he hzero.ge) hv))

end UniqueCFT.Entropy.Sweep.Curve.CrossingScale
end
