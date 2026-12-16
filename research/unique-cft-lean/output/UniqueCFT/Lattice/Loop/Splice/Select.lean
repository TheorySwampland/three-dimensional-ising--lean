module

public import UniqueCFT.Lattice.Loop.Splice.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a good auxiliary radius independently of the measured
radius. A single good disk suffices at both stations, and the cutoff
for the backward arm is unrestricted above. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Narrow Curve MeasureTheory Filter

variable {g : Bend} {r b L : ℝ} {allowed : ℝ → Prop}

theorem Guard.choose (h : Guard g r b) (hl : 4*r ≤ L)
    (ha : ∀ᵐ x ∂volume.restrict (Ioi 0), allowed x) :
    ∃ ρ δ, Aperture g r b L ρ δ ∧ allowed ρ := by
  have hu : 0 < g.d/1024 := div_pos g.radius (by norm_num)
  have hn : (volume : Measure ℝ) (Ioo 0 (g.d/1024)) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hu)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo 0 (g.d/1024))) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  have hi : Ioo 0 (g.d/1024) ⊆ Ioi 0 := fun _ hx => hx.1
  obtain ⟨ρ,hρ,hp⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hi ha)).exists
  let δ := min (ρ/32) (ρ^2/(8*g.T))
  have ht : 0 < 8*g.T := mul_pos (by norm_num) g.total
  have hs := hρ.1
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (by positivity) ht)
  refine ⟨ρ,δ,⟨h,hl,hδ,?_,?_,?_⟩,hp⟩
  · linarith only [show δ ≤ ρ/32 from min_le_left _ _]
  · linarith only [hρ.2]
  rw [mul_comm,← le_div_iff₀ ht]
  exact min_le_right _ _

theorem Guard.bridge (h : Guard g r b)
    {accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    (ha : ∀ᵐ x ∂volume.restrict (Ioi 0), allowed x)
    (he : ∀ {L ρ δ : ℝ}, ∀ k : Aperture g r b L ρ δ, allowed ρ →
      accept k.plan.gate (ball 0 r) (head g r b) (tail g r b L)) :
    ∀ᶠ L in atTop, RegularBridge allowed accept (ball 0 r) (tail g r b L) (head g r b) := by
  filter_upwards [eventually_ge_atTop (4*r)] with L hl
  obtain ⟨ρ,δ,k,hk⟩ := h.choose hl ha
  exact k.regular hk (he k hk)

end UniqueCFT.Entropy.Sweep.Splice
end
