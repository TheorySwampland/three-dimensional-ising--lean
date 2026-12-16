module

public import UniqueCFT.Conformal.Modular.Inclusion.Flow
public import UniqueCFT.Conformal.Domain.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A half-plane coordinate on the modular strip

The map z ↦ −log(1−z) lands in the strip at all positive heights.
Its regular real boundary below 1 is enough to recover all boundary
values by translation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E}
    (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (hs : HalfSided M N)

open Complex Borchers Filter
open scoped Topology

abbrev edge := {z : ℂ | 0 ≤ z.im}

def coordinate (z : ℂ) : ℂ := -log (1-z)

theorem coordinate_open {z : ℂ} (hz : 0 < z.im) : coordinate z ∈ interior := by
  have hi : (1-z).im < 0 := by simpa using hz
  change 0 < (coordinate z).im ∧ (coordinate z).im < Real.pi
  rw [coordinate, neg_im, log_im]
  exact ⟨neg_pos.mpr (arg_neg_iff.mpr hi), neg_lt.mp (neg_pi_lt_arg _)⟩

theorem coordinate_real {x : ℝ} (hx : x < 1) :
    coordinate x = ((-Real.log (1-x) : ℝ) : ℂ) := by
  rw [coordinate, ofReal_neg, ofReal_log (sub_pos.mpr hx).le, ofReal_sub, ofReal_one]

theorem coordinate_diff {z : ℂ} (hz : 0 < z.im ∨ z.re < 1) :
    DifferentiableAt ℂ coordinate z := by
  have he : 1-z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    rcases hz with hh | hh
    · right
      exact (show (1-z).im < 0 by simpa using hh).ne
    · left
      simpa using sub_pos.mpr hh
  exact ((differentiableAt_const _).sub differentiableAt_id).clog he |>.neg

/-- A contractive continuation before extending its real boundary. -/
def initialAxis (z : ℂ) : E →L[ℂ] E := W hin (coordinate z)

theorem initialAxis_hol (v : E) :
    DifferentiableOn ℂ (fun z => initialAxis hin z v) EOW.UpperHalfPlane :=
  ((W_family hin).hol v).comp
    (fun _ hz => (coordinate_diff (.inl hz)).differentiableWithinAt)
    (fun _ hz => coordinate_open hz)

theorem initialAxis_contract {z : ℂ} (hz : 0 < z.im) (v : E) :
    ‖initialAxis hin z v‖ ≤ ‖v‖ :=
  (W_family hin).bound _ (punctured_le (interior_le (coordinate_open hz))) v

theorem initialAxis_cont (v : E) {t : ℝ} (ht : t < 1) :
    ContinuousWithinAt (fun z => initialAxis hin z v) edge (t : ℂ) := by
  have h₁ : coordinate (t : ℂ) ∈ strip := by rw [coordinate_real ht]; exact base_point _
  have h₂ : ContinuousAt coordinate (t : ℂ) := (coordinate_diff (.inr ht)).continuousAt
  have h₃ : ∀ᶠ z in 𝓝[edge] (t : ℂ), coordinate z ∈ strip := by
    have hlt : ∀ᶠ z in 𝓝 (t : ℂ), z.re < 1 :=
      continuous_re.continuousAt.eventually (gt_mem_nhds ht)
    filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with z hz h
    rcases (show 0 ≤ z.im from hz).eq_or_lt with he | hp
    · have he' : (z.re : ℂ) = z := Complex.ext rfl he
      rw [← he', coordinate_real h]
      exact base_point _
    · exact punctured_le (interior_le (coordinate_open hp))
  exact ((W_family hin).cont v _ h₁).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h₂.tendsto.mono_left nhdsWithin_le_nhds, h₃⟩)

include hs in
theorem initialAxis_real {t : ℝ} (ht : t < 1) (v : E) :
    initialAxis hin t v = shift hin hs t v := by
  rw [initialAxis, coordinate_real ht, W_bottom, shift_bottom hin hs, neg_neg,
    Real.exp_log (sub_pos.mpr ht), sub_sub_cancel]

end UniqueCFT.Modular.Inclusion
end
