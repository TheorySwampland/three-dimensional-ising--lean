module

public import UniqueCFT.Entropy.Notch.Seam
public import UniqueCFT.Lattice.Planar.CurveTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The graph of a roof is removable on the actual magnetic plane,
including when the plane region itself is unbounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Narrow Geometry.Wedge PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)

theorem roof_cover {f : Profile} (hf : Roof f) (i : Patch) :
    CurveCover (i.window ∩ {z : ℂ | z.im = f z.re}) := by
  obtain ⟨R,hR,hb⟩ := i.bounded.exists_pos_norm_lt
  obtain ⟨L,hL,hl⟩ := hf.slope
  let γ : ℝ → ℂ := fun x => ⟨x,f x⟩
  have hg : LipschitzWith ⟨1+L,by positivity⟩ γ := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm,Real.dist_eq]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |x-y| + |f x - f y| ≤ (1+L)*|x-y|
    rw [add_mul,one_mul,abs_sub_comm (f x)]
    exact add_le_add le_rfl (hl x y)
  refine ⟨γ,-R,R,neg_le_self hR.le,
    hg.lipschitzOnWith.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc _ _),?_⟩
  rintro z ⟨hz,ht⟩
  refine ⟨z.re,abs_le.mp ((Complex.abs_re_le_norm z).trans (hb z hz).le),?_⟩
  exact Complex.ext rfl (show z.im = f z.re from ht).symm

include hμ in
theorem notch_removable : Notch.Removable (represent e ∘ D.openNet) := by
  intro f hf U V W hu hv hw hc
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    D.openNet_eq hu, D.openNet_eq hv, D.openNet_eq hw, ← represent_join]
  apply represent_mono
  apply D.net_le_of_local_curve (locallyGenerated (ν := ν) hμ) (roof_cover hf)
  rintro z ⟨hz,hn⟩
  rcases hc z hz hn with h | h
  · obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hv z h
    exact ⟨r,hr,(D.isotone hs).trans (le_join_left _ _)⟩
  · obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hw z h
    exact ⟨r,hr,(D.isotone hs).trans (le_join_right _ _)⟩

end UniqueCFT.Entropy.Planar.Records
end
