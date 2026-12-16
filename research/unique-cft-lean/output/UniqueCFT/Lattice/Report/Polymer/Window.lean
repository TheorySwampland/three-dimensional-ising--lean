module

public import UniqueCFT.Lattice.Report.Polymer.Transfer
public import UniqueCFT.Lattice.Report.Polymer.Microscope

/-! The analytic ratio differs from the physical finite trial by an
exponentially small amount throughout a real neighborhood. No prior
uniqueness of the real infinite-volume law is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open Response.Block (owner owner_mem owner_eq)
open Seam (cell)
open Entropy (Pattern)
open Radial.Step (input)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j k : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {r C δ ε : ℝ} {I J T : Finset Site}

namespace Frame

open MeasureTheory
open Instrument (likelihood likelihood_integral_pos)

variable (F : Frame D s) (j : ℕ) (v : Radial.Space P.menu.A)
    (b : Site → P.menu.A) {U E : Finset Site} {z : ℂ}

theorem weighted_microscope (hE : Disjoint E (input n j))
    (hU : ∀ i ∈ E ∪ input n j, owner n i ∈ U) :
    total U (fun y => ((F.fineMass U y * F.tilt j v b (microscope D s j y) *
        frozen D s E y : ℝ):ℂ)) (initial a s n) =
      (F.finiteMean j v b E : ℂ) *
        ((∫ σ, likelihood F.W.copies E (fun _ => a) σ ∂ν.val.toMeasure : ℝ):ℂ) := by
  rw [total,← Complex.ofReal_sum,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (F.microscope_sum hE hU (F.tilt j v b))

theorem finite_transfer (h : ∀ x, ‖z - F.output j (F.delta v) (letter D v) b x‖ ≤ C)
    (hE : Disjoint E (input n j)) :
    Tracks z C (F.finiteMean j v b E : ℂ) (F.finiteMean j v (substitute a b) E : ℂ) := by
  let U := box (j+3) ∪ (E ∪ input n j).image (owner n)
  have hu : box (j+3) ⊆ U := Finset.subset_union_left
  have hh (i) (hi : i ∈ E ∪ input n j) : owner n i ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have h₁ := F.mixture j v b hu h (frozen_nonneg D s E)
    (frozen_independent D s hE) (initial a s n)
  rw [F.weighted_microscope _ _ _ hE hh,F.weighted_microscope _ _ _ hE hh] at h₁
  have hp := likelihood_integral_pos F.W.copies ν.val E (fun _ => a)
  simpa only [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')] using h₁.div hp

theorem compare (h : ∀ x, ‖z - F.output j (F.delta v) (letter D v) b x‖ ≤ C)
    (hc : 0 ≤ C) : ‖z - Complex.exp (D.trial j b v : ℂ)‖ ≤ C :=
  F.to_trial j v b hc fun _ hE => F.finite_transfer j v b h hE

theorem approximation
    (hb : Gate.Built (F.shiftWeight j (F.delta v) (letter D v)) C) (hc : C ≤ gap/8)
    (hg : ∀ t b, ‖letter D v t b - F.reference t b‖ ≤ 1) :
    ‖F.atOrigin j (F.delta v) (letter D v) b - Complex.exp (D.trial j b v : ℂ)‖ ≤
      4 * displayBound P * (1/radius)^j := by
  have := displayBound_pos P
  have := zero_lt_one.trans radius_gt
  exact F.compare j v b (fun x => (F.signal j hb hc hg).2.2 b (initial a s n) x)
    (by positivity)

end Frame

end UniqueCFT.Report.Polymer
end
