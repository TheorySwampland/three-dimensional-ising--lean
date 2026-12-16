module

public import UniqueCFT.Lattice.Narrow.Family
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite-variation parametrization need not have a closed image.
Parametrize the image by accumulated variation and extend across jumps
to put the same seam in a compact rectifiable curve. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.CurveCover

open Set Metric

private theorem path_dist {γ : ℝ → ℂ} {s : Set ℝ} (h : BoundedVariationOn γ s)
    {u x y : ℝ} (hu : u ∈ s) (hx : x ∈ s) (hy : y ∈ s) :
    dist (γ x) (γ y) ≤ dist (variationOnFromTo γ s u x) (variationOnFromTo γ s u y) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm (variationOnFromTo γ s u x)]
    exact this hy hx (le_of_not_ge hxy)
  have hl := h.locallyBoundedVariationOn
  rw [dist_comm (variationOnFromTo γ s u x), Real.dist_eq,
    variationOnFromTo.sub_right hl hu hy hx, abs_of_nonneg (variationOnFromTo.nonneg_of_le _ _ hxy),
    variationOnFromTo.eq_of_le _ _ hxy, dist_edist]
  exact ENNReal.toReal_mono (hl x y hx hy)
    (eVariationOn.edist_le γ ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩)

theorem compact_extension {Γ : Set ℂ} (h : CurveCover Γ) :
    ∃ K, IsCompact K ∧ CurveCover K ∧ Γ ⊆ K := by
  classical
  obtain ⟨γ, u, v, huv, hγ, hΓ⟩ := h
  let I := Icc u v
  let p := variationOnFromTo γ I u
  let S := p '' I
  have hu : u ∈ I := left_mem_Icc.mpr huv
  have hv : v ∈ I := right_mem_Icc.mpr huv
  let a := fun t => if ht : t ∈ S then ht.choose else u
  have ha (t : ℝ) (ht : t ∈ S) : a t ∈ I ∧ p (a t) = t := by
    rw [show a t = ht.choose from dite_eq_left ht]
    exact ht.choose_spec
  have hf : LipschitzOnWith 1 (γ ∘ a) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh : dist (γ (a x)) (γ (a y)) ≤ dist (p (a x)) (p (a y)) :=
      path_dist hγ hu (ha x hx).1 (ha y hy).1
    simpa only [Function.comp_apply, (ha x hx).2, (ha y hy).2, NNReal.coe_one, one_mul] using hh
  obtain ⟨g, hg, he⟩ := hf.extend_finite_dimension
  have hm : MonotoneOn p I := variationOnFromTo.monotoneOn hγ.locallyBoundedVariationOn hu
  have hb : BoundedVariationOn g (Icc (p u) (p v)) :=
    hg.lipschitzOnWith.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc _ _)
  refine ⟨_, isCompact_Icc.image hg.continuous, ⟨g, p u, p v, hm hu hv huv, hb, Subset.rfl⟩,
    hΓ.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hs : p x ∈ S := ⟨x, hx, rfl⟩
  refine ⟨p x, ⟨hm hu hx hx.1, hm hx hv hx.2⟩, ?_⟩
  rw [← he hs]
  apply dist_le_zero.mp
  have hd : dist (γ (a (p x))) (γ x) ≤ dist (p (a (p x))) (p x) :=
    path_dist hγ hu (ha _ hs).1 hx
  rw [(ha _ hs).2, dist_self] at hd
  exact hd

end UniqueCFT.Narrow.CurveCover
end
