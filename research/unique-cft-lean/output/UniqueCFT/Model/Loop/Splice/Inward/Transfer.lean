module

public import UniqueCFT.Model.Loop.Splice.Inward.Selection
public import UniqueCFT.Model.Loop.Splice.Inward.VerticalBridge
public import UniqueCFT.Model.Loop.Splice.Ground
public import UniqueCFT.Lattice.Loop.Splice.Inward.Grow
public import UniqueCFT.Entropy.Splice.Inward.Outer

/-! Arbitrarily large actual inward windows. The two successive
openings use the same magnetic subsequence, with both thresholds
selected from its common full measure set of contact radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Entropy Entropy.Sweep Entropy.Sweep.Splice.Inward
open Entropy.Sweep.Inner.Saturation Entropy.Pulse GNS.Spectrum
open Geometry.Collar.Band (levels)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {n : NormalizationTest} {a t : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν n a μ}
    {hR : IsWightmanReconstruction μ R}

theorem Entropy.Sweep.Splice.Inward.Track.cuts_motion (p : Track)
    (s : Curve.LineCut.State) (hs : s.Fits) (x : ℝ) (hx : x ∈ levels p.first)
    (y : ℝ) (hy : y ∈ levels p.first) (hxy : x < y)
    (z : ℂ) (hz : z ∈ closure (s.area (p.cuts x).gate.inner)) :
    lift p.r p.b ((p.r-x/256)/(p.r-y/256)) z ∈
      interior (closure (s.area (p.cuts y).gate.inner)) := by
  rw [p.cuts_eq hx] at hz
  rw [p.cuts_eq hy]
  exact p.tight_grow p.first_pos hx hy hxy (p.level_max hy) rfl (p.threshold hx)
    (p.threshold hy) hs hz

namespace FixedArmLimit

theorem inward_transfer (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hg : ∀ᵐ ρ ∂volume.restrict (Ioi 0), AtRadius ν t (GNS.unitContact hμ hR) ρ)
    (p : Track) : InwardTransfer hμ hR t p.r p.b p.s p.d := by
  apply frequently_atTop.mpr
  intro K
  obtain ⟨L,hl,u,hr,hb,hs,hd,hu⟩ := ((eventually_ge_atTop K).and p.arbitrary).exists
  obtain ⟨T,hT,ht⟩ := u.selected_transfer h hα hg u.cuts_motion h.core_corners
    (fun v => v.regular_tight h _ hg)
  rw [hr,hb,hs,hd] at ht
  exact ⟨T,hl.trans (hu ▸ hT),ht⟩

theorem inward_family (hμ : IsSubsequentialScalingLimit ν n a μ)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) : InwardFamily hμ hR α := by
  intro t h hg b d hb hn hd hw
  exact h.inward_transfer hα hg
    (Track.initial (r := 1/2000) (s := 10000) (by norm_num) hb (by norm_num) hn hd hw)

end FixedArmLimit
end UniqueCFT
end
