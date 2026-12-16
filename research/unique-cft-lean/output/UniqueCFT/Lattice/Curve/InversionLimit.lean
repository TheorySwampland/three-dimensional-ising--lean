module

public import UniqueCFT.Lattice.Curve.Inversion

/-! Closure and continuity at the omitted point of a planar
inversion. A function constant outside a bounded neighborhood
extends continuously across that point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Filter Metric Bornology
open scoped Topology

variable {c z : ℂ} {A : Set ℂ}

theorem punctured_point (hb : IsBounded A) (hc : c ∉ closure A) :
    0 ∉ closure (punctured c A) := by
  rw [punctured_eq (fun h => hc (subset_closure h))]
  have hi : Isometry (fun z : ℂ => c + z) := Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
  exact zero_notMem (hi.antilipschitzWith.isBounded_preimage hb) (translated_avoids hc)

theorem punctured_limit (hz : z ≠ 0) (h : z ∈ closure (punctured c A)) :
    c + inv z ∈ closure A := by
  have ht : ContinuousAt (fun z => c + inv z) z :=
    continuousAt_const.add (continuousAt_inv hz)
  exact closure_mono (image_subset_iff.mpr (show punctured c A ⊆
    (fun w => c + inv w) ⁻¹' A from fun _ hw => hw.2)) (mem_closure_image ht h)

def pull (c : ℂ) (f : ℂ → ℝ) (b : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then b else f (c + inv z)

theorem pull_at {f : ℂ → ℝ} {b : ℝ} (hz : z ≠ 0) :
    pull c f b z = f (c + inv z) := by simp [pull,hz]

theorem pull_continuous {f : ℂ → ℝ} {b : ℝ} (hf : Continuous f)
    (hb : IsBounded A) (hc : c ∉ closure A) (h : ∀ z ∉ A, f z = b) :
    Continuous (pull c f b) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : ∀ᶠ z in 𝓝 (0:ℂ), b = pull c f b z := by
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem (punctured_point hb hc)]
        with w hw
      by_cases he : w = 0
      · simp [pull,he]
      rw [pull_at he]
      exact (h _ (fun hx => hw (subset_closure ⟨he,hx⟩))).symm
    exact continuousAt_const.congr he
  have ht : ContinuousAt (fun z => f (c + inv z)) z :=
    hf.continuousAt.comp (continuousAt_const.add (continuousAt_inv hz))
  exact ht.congr ((eventually_ne_nhds hz).mono fun _ hw => (pull_at hw).symm)

end UniqueCFT.Geometry.Kelvin
end
