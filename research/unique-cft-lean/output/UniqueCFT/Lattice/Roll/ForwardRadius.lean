module

public import UniqueCFT.Lattice.Roll.ForwardWindow
public import UniqueCFT.Lattice.Inner.Saturation.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common good terminal radius can be chosen after fixing any
positive aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real MeasureTheory Entropy.Sweep.Inner.Saturation
open QFTModel.Ising3D (CriticalState)

variable {ν : CriticalState} {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {c : ℝ}

theorem small_radius (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r)
    (hc : 0 < c) : ∃ ρ ∈ Ioo 0 c, AtRadius ν t q ρ := by
  have hn : (volume : Measure ℝ) (Ioo 0 c) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hc)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo 0 c)) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  exact ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset (show Ioo 0 c ⊆ Ioi 0 from Ioo_subset_Ioi_self) hg)).exists

theorem twin_radius (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r)
    (hc : 0 < c) : ∃ ρ ∈ Ioc 0 (1/2000000), 40*ρ ≤ c ∧ AtRadius ν t q ρ := by
  obtain ⟨ρ,hρ,ha⟩ := small_radius hg (show 0 < min (c/40) (1/2000000) by positivity)
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hρ.2
  exact ⟨ρ,⟨hρ.1,hu.le⟩,by linarith only [hl],ha⟩

end UniqueCFT.Geometry.Roll
end
