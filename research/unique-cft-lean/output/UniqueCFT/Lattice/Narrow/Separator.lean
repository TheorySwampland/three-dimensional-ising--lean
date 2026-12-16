module

public import UniqueCFT.Lattice.Narrow.Union
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! A bounded endpoint can be separated from an arbitrary distant set by
a boundary made of finitely many circular arcs. The boundary is null and
has a positive margin to both endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open Set Metric MeasureTheory Bornology

/-- A bounded open region with a rectifiable null frontier, at distance
at least r from both sets. Only the first endpoint must be bounded. -/
structure Separator (A B : Set ℂ) (r : ℝ) where
  region : Set ℂ
  open_region : IsOpen region
  bounded : IsBounded region
  inside : A ⊆ region
  outside : B ⊆ regionᶜ
  cover : CurveCover (frontier region)
  null : volume (frontier region) = 0
  buffer : ∀ x ∈ A ∪ B, ∀ z ∈ frontier region, r ≤ dist x z

theorem CurveCover.sphere (c : ℂ) (r : ℝ) : CurveCover (Metric.sphere c r) := by
  have hc : ContDiffOn ℝ 1 (circleMap c r) (Icc (-Real.pi) Real.pi) := by
    have he : ContDiffOn ℝ 1 (fun t : ℝ => (t : ℂ)) (Icc (-Real.pi) Real.pi) :=
      Complex.ofRealCLM.contDiff.contDiffOn
    exact contDiffOn_const.add (contDiffOn_const.mul (he.mul contDiffOn_const).cexp)
  refine (CurveCover.smooth (by linarith [Real.pi_pos]) hc).mono ?_
  intro z hz
  refine ⟨(z - c).arg, abs_le.mp (Complex.abs_arg_le_pi _), ?_⟩
  have he : ‖z - c‖ = r := by rwa [Metric.mem_sphere, dist_eq_norm] at hz
  refine sub_left_inj.mp (show circleMap c r (z - c).arg - c = z - c from ?_)
  rw [circleMap_sub_center, ← he, circleMap_zero_norm_arg]

variable {A B : Set ℂ} {r : ℝ}

/-- A finite r-net in A determines the open union of radius-2r disks. -/
theorem exists_separator (hA : IsBounded A) (hr : 0 < r)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, 4 * r ≤ dist x y) : Nonempty (Separator A B r) := by
  have ht : TotallyBounded A := hA.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨P, hp, hfin, hc⟩ := Metric.finite_approx_of_totallyBounded ht r hr
  let U := ⋃ p ∈ P, ball p (2 * r)
  have ho : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hu : IsBounded U := (isBounded_biUnion hfin).mpr fun _ _ => isBounded_ball
  have ha : A ⊆ U := by
    intro x hx
    obtain ⟨p, hp', h⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion₂.mpr ⟨p, hp', ball_subset_ball (by linarith : r ≤ 2 * r) h⟩
  have hb : B ⊆ Uᶜ := by
    intro y hy h
    obtain ⟨p, hp', h⟩ := mem_iUnion₂.mp h
    rw [mem_ball, dist_comm] at h
    linarith only [hr, h, hsep _ (hp hp') y hy]
  have hs : frontier U ⊆ ⋃ p ∈ P, sphere p (2 * r) := by
    intro z hz
    obtain ⟨p, hp', h⟩ := mem_iUnion₂.mp
      (hfin.frontier_biUnion_subset (fun p => ball p (2 * r)) hz)
    exact mem_iUnion₂.mpr ⟨p, hp', frontier_ball_subset_sphere h⟩
  refine ⟨U, ho, hu, ha, hb, ?_, ?_, ?_⟩
  · apply CurveCover.mono _ hs
    simpa only [hfin.mem_toFinset] using
      CurveCover.biUnion hfin.toFinset (f := fun p => sphere p (2 * r))
        (fun p _ => CurveCover.sphere p (2 * r))
  · exact measure_mono_null hs ((measure_biUnion_null_iff hfin.countable).mpr
      fun p _ => Measure.addHaar_sphere volume p _)
  · intro x hx z hz
    rcases hx with hx | hx
    · obtain ⟨p, hp', hxp⟩ := mem_iUnion₂.mp (hc hx)
      have hn : z ∉ U := by
        rw [ho.frontier_eq] at hz
        exact hz.2
      have he : 2 * r ≤ dist z p := le_of_not_gt fun h =>
        hn (mem_iUnion₂.mpr ⟨p, hp', mem_ball.mpr h⟩)
      rw [mem_ball] at hxp
      linarith only [he, hxp, dist_triangle z x p, dist_comm z x]
    · obtain ⟨p, hp', hzp⟩ := mem_iUnion₂.mp (hs hz)
      rw [mem_sphere] at hzp
      linarith only [hsep p (hp hp') x hx, hzp, hr, dist_triangle x z p, dist_comm p x]

end UniqueCFT.Narrow
end
