module

public import UniqueCFT.Lattice.Loop.ContactPort
import Mathlib.Tactic.Linarith

/-!
Only three line segments and two complete disk boundaries are needed
as exceptional curves. They also cover the endpoints of the central
interval at each concave crossing.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Narrow Curve

def lineSegment (m c : ℝ) := {z : ℂ | side m z = c ∧ ‖z‖ ≤ 20}

theorem lineSegment_cover (m c : ℝ) : CurveCover (lineSegment m c) := by
  let f (t : ℝ) := (rotation (normalFrame m)).symm ((c:ℂ) + t*Complex.I)
  have hc : ContDiff ℝ 1 f :=
    (rotation (normalFrame m)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  refine (CurveCover.smooth (by norm_num : (-20:ℝ) ≤ 20) hc.contDiffOn).mono ?_
  intro z hz
  let w := rotation (normalFrame m) z
  have hw : w.re = c := hz.1
  have hi : |w.im| ≤ 20 :=
    (Complex.abs_im_le_norm w).trans (((rotation (normalFrame m)).norm_map z).trans_le hz.2)
  refine ⟨w.im,abs_le.mp hi,?_⟩
  unfold f
  rw [← hw,Complex.re_add_im]
  exact (rotation (normalFrame m)).symm_apply_apply z

def outerRim (m D ρ : ℝ) (o : Bool) := {z : ℂ | ‖outerFrame m D ρ o z‖ = ρ}

theorem outerRim_cover (m D ρ : ℝ) (o : Bool) : CurveCover (outerRim m D ρ o) := by
  let a := Complex.mk 0 (D-ρ)
  let z := (rotation (rayFrame m o)).symm a
  apply (CurveCover.sphere z ρ).mono
  intro w hw
  rw [mem_sphere,← (frame_isometry (rayFrame m o) a).dist_eq,
    show frame (rayFrame m o) a z = 0 by simp [frame,z],dist_zero_right]
  exact hw

def portSeam (m D ρ : ℝ) :=
  (lineSegment m 0 ∪ (lineSegment m (ρ/2) ∪ lineSegment m (-(ρ/2)))) ∪
    (outerRim m D ρ false ∪ outerRim m D ρ true)

theorem portSeam_cover (m D ρ : ℝ) : CurveCover (portSeam m D ρ) :=
  ((lineSegment_cover _ _).union ((lineSegment_cover _ _).union
    (lineSegment_cover _ _))).union ((outerRim_cover _ _ _ _).union
      (outerRim_cover _ _ _ _))

theorem half_mem_portSeam {m D ρ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 20) (he : |side m z| = ρ/2) :
    z ∈ portSeam m D ρ := by
  refine Or.inl (Or.inr ?_)
  rcases le_total 0 (side m z) with hp|hp
  · exact Or.inl ⟨(abs_of_nonneg hp).symm.trans he,hz⟩
  rw [abs_of_nonpos hp] at he
  exact Or.inr ⟨neg_eq_iff_eq_neg.mp he,hz⟩

theorem rim_mem_portSeam {m D ρ : ℝ} {z : ℂ} {o : Bool} (hz : ‖outerFrame m D ρ o z‖ = ρ) :
    z ∈ portSeam m D ρ := by
  cases o
  · exact Or.inr (Or.inl hz)
  exact Or.inr (Or.inr hz)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
