module

public import UniqueCFT.Entropy.Pressure.Additive

/-!
# The intrinsic pressure of a finite test

A supremum over positive chords avoids any dependence on a chart,
realization, or auxiliary space. The first-variation formula identifies
this definition with the energy infimum on all admissible profiles.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Filter Topology
open scoped ENNReal

def first (J : Profile → ℝ) (g f : Profile) : ℝ≥0∞ :=
  ⨆ s : ℝ, ⨆ _ : 0 < s, secantRate J g f s

structure Regular (J : Profile → ℝ) : Prop where
  variation : Variation J (first J)
  add : ∀ {g f h}, Direction g → Direction f → Direction h →
    first J g (f+h) = first J g f + first J g h

variable {J : Profile → ℝ} {p : Profile → Profile → ℝ≥0∞} {f g h : Profile}

theorem le_first {s : ℝ} (hs : 0 < s) :
    secantRate J g f s ≤ first J g f :=
  le_iSup_of_le s <| le_iSup_of_le hs le_rfl

theorem Variation.first_eq (v : Variation J p) (hg : Direction g) (hf : Direction f) :
    first J g f = p g f := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun hs => v.rate_le hg hf hs
  · apply le_of_tendsto (v.limit hg hf)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact le_first hs

theorem Variation.intrinsic (v : Variation J p) : Variation J (first J) where
  anti := v.anti
  continuous := v.continuous
  limit hg hf := by rw [v.first_eq hg hf]; exact v.limit hg hf
  nested hg hh hf hgh := by
    rw [v.first_eq hg hf, v.first_eq hh hf]
    exact v.nested hg hh hf hgh

theorem regular_of_envelope {E : Type*} {cover : Profile → Set E}
    {energy : Profile → E → ℝ≥0∞}
    (v : Variation J (envelope cover energy))
    (he : ∀ {f h}, Direction f → Direction h → ∀ x, energy (f+h) x = energy f x + energy h x) :
    Regular J where
  variation := v.intrinsic
  add hg hf hh := by
    rw [v.first_eq hg hf, v.first_eq hg hh, v.first_eq hg (hf.add hh)]
    exact envelope_add v hg hf hh (fun x _ => he hf hh x)

theorem Regular.loss_le (v : Regular J) (hg : Direction g) (hf : Direction f) :
    ENNReal.ofReal (J g-J (g+f)) ≤ first J g f := by
  simpa only [secantRate, one_smul, div_one] using v.variation.rate_le hg hf one_pos

end UniqueCFT.Entropy.Pressure
end
