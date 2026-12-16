module

public import UniqueCFT.Entropy.Splice.Inward.Family
public import UniqueCFT.Entropy.Splice.Inward.Origin
public import UniqueCFT.Lattice.Loop.Splice.Inward.TightValid
public import UniqueCFT.Model.Loop.Splice.Inward.Channel
public import UniqueCFT.Model.Loop.Splice.Wall
import Mathlib.Tactic.Linarith

/-! A single choice avoids the exceptional apertures and the
exceptional outer lengths. The observation radius grows strictly
with the aperture and stays above the requested cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set MeasureTheory Curve Pulse GNS.Spectrum
open Geometry.Collar.Band (levels levels_bend lowCut highCut)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {n : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (p : Track) {x y : ℝ}

def first := p.ρ/4
def last := (1+1/128)*p.first

theorem first_pos : 0 < p.first := div_pos p.size (by norm_num)

theorem first_lt_last : p.first < p.last := by
  unfold last
  linarith only [p.first_pos]

theorem level_pos (hx : x ∈ levels p.first) : 0 < x := p.first_pos.trans_le hx.1

theorem level_max (hx : x ∈ levels p.first) : x ≤ p.ρ := by
  have hh := hx.2
  unfold first at hh
  linarith only [hh,p.size]

theorem first_range (hx : x ∈ Ioo p.first p.last) : x ∈ Ioo p.first (2*p.first) :=
  ⟨hx.1,hx.2.trans (by unfold last; linarith only [p.first_pos])⟩

def shift (x : ℝ) (hx : x ∈ levels p.first) := p.adjust x (p.level_pos hx) (p.level_max hx)

theorem shift_farther (hx : x ∈ levels p.first) : p.L ≤ (p.shift x hx).L :=
  p.outer_adjust x (p.level_pos hx)

theorem threshold (hx : x ∈ levels p.first) :
    (p.shift x hx).tightPlan.Bend (lowCut x) (highCut p.first x) :=
  levels_bend p.first_pos hx rfl

def moved (x : ℝ) (hx : x ∈ levels p.first) :=
  (p.shift x hx).tightPlan.flex (p.threshold hx)

def cuts (x : ℝ) := if hx : x ∈ levels p.first then p.moved x hx else p.tightPlan

theorem cuts_eq (hx : x ∈ levels p.first) : p.cuts x = p.moved x hx := dite_eq_left hx

theorem cuts_valid (x : ℝ) (hx : x ∈ Icc p.first p.last) : (p.cuts x).Valid := by
  rw [p.cuts_eq hx]
  exact (p.shift x hx).tight_flex_valid (p.threshold hx)

theorem ratio_pos (x : ℝ) (hx : x ∈ Icc p.first p.last) : 0 < p.r-x/256 := by
  linarith only [p.room,p.size,p.level_max hx]

theorem cuts_children {allowed : ℝ → Prop} {accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    (hx : x ∈ levels p.first) (ha : allowed x)
    (hi : RegularBridge allowed accept (p.shift x hx).core
      ((p.shift x hx).tight false) ((p.shift x hx).tight true)) (k : ℕ) :
    RegularBridge allowed accept ((p.moved x hx).gate.base k)
      ((p.moved x hx).gate.piece false k) ((p.moved x hx).gate.piece true k) := by
  cases k
  · exact hi
  exact .terminal p.axis (p.shift x hx).offset (p.level_pos hx) ha rfl Subset.rfl Subset.rfl

theorem choose_shift (hμ : IsSubsequentialScalingLimit ν n a μ)
    (hR : IsWightmanReconstruction μ R) {allowed : ℝ → Prop}
    (ha : ∀ᵐ ρ ∂volume.restrict (Ioi (0:ℝ)), allowed ρ)
    {X Z : Set ℝ} (hX : X.Countable) (hZ : Z.Countable) :
    ∃ x, ∃ hx : x ∈ Ioo p.first p.last,
      let u := p.shift x (Ioo_subset_Icc_self hx)
      x ∉ X ∧ u.L ∉ Z ∧ allowed x ∧
        u.Prepared (planeNet (completedGround hμ hR).net) p.first x := by
  have hh := hZ.preimage p.adjust_strict.injective
  have hp := p.countable_prepared hμ hR p.first_pos
    (by unfold first; linarith only [p.room,p.size])
  obtain ⟨x,hx,hn,hg⟩ := choose_level p.first_pos ((hX.union hh).union hp) ha
  exact ⟨x,hx,fun h => hn (.inl (.inl h)),fun h => hn (.inl (.inr h)),hg,
    by_contra fun he => hn (.inr ⟨p.first_range hx,he⟩)⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
