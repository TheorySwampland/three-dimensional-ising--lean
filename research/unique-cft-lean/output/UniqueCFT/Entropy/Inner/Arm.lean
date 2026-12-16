module

public import UniqueCFT.Entropy.Inner.Potential
public import UniqueCFT.Entropy.Inner.Loss
public import UniqueCFT.Entropy.SweepArm
public import UniqueCFT.Entropy.SweepResult
import Mathlib.Tactic.Ring

/-! A finite-arm law at the actual lattice spacing. The relative lengths
are in units of the disk radius and the first argument is the front arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {S : Finset Site → ℝ} {m : ℝ → ℂ → ℝ} {c ε r u v w : ℝ}

theorem Mask.abs_le_one (hm : Mask m ε) (r : ℝ) (z : ℂ) : |m r z| ≤ 1 := by
  rw [abs_of_nonneg (hm.nonneg r z)]
  exact hm.le_one r z

theorem weightedContact_mono_left (h : Submodular S) (hb : SiteBound S c)
    (huv : u ≤ v) (hv : 0 ≤ v) (hw : 0 ≤ w) (hm : Mask m ε) (r : ℝ) :
    weightedContact S r u w (m r) ≤ weightedContact S r v w (m r) := by
  have he : wing r (-u) 0 ⊆ wing r (-v) 0 :=
    Set.sdiff_subset_sdiff_left (tube_mono (neg_le_neg huv) le_rfl _)
  exact integral_mono (integrable_capReading hb (window_wing _ _ _) _ _ (hm.at_radius r)
    (hm.abs_le_one r)) (integrable_capReading hb (window_wing _ _ _) _ _ (hm.at_radius r)
      (hm.abs_le_one r)) (capReading_mono h (window_wing _ _ _) he (wing_disjoint r hv hw).symm
        (hm.nonneg r))

/-- The contact for a masked cap is a genuine finite-arm law. No
uniqueness or regularity of a scaling limit is required. -/
theorem relative_armLaw (h : StripEntropy S c) (hr : 0 < r) (hm : Mask m ε)
    (ht : ∀ (u : ℝ) (z : ℂ), m r ((u : ℂ) + z) = m r z) :
    ArmLaw (fun a b => weightedContact S r (b*r) (a*r) (m r)) (r * contactRate S r) := by
  have he (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      weightedContact S r (b*r) (a*r) (m r) =
        capPotential S r (m r) (a*r) + capPotential S r (m r) (b*r) -
        capPotential S r (m r) ((a+b)*r) := by
    rw [weightedContact_eq h.translate h.site (mul_nonneg hb hr.le) (mul_nonneg ha hr.le)
      (hm.at_radius _) (hm.abs_le_one _) ht, add_mul, add_comm (b*r), add_comm (capPotential _ _ _ _)]
  constructor
  · intro a b ha hb
    exact weightedContact_nonneg h.submod (mul_nonneg hb hr.le)
      (mul_nonneg ha hr.le) (hm.nonneg r) r
  · intro a ha b hb d hd hbd
    exact weightedContact_mono_left h.submod h.site (mul_le_mul_of_nonneg_right hbd hr.le)
      (mul_nonneg hd hr.le) (mul_nonneg ha hr.le) hm r
  · intro a b d ha hb hd
    rw [he a (b+d) ha (add_nonneg hb hd), he b d hb hd, he a b ha hb,
      he (a+b) d (add_nonneg ha hb) hd, add_assoc a b d]
    ring
  · intro a b ha hb
    have ha' := mul_nonneg ha hr.le
    have hb' := mul_nonneg hb hr.le
    apply (weightedContact_le h.submod h.site hb' ha' (hm.at_radius r)
      (hm.nonneg r) (hm.le_one r) r).trans
    apply ((h.straightSweep hr).contact_bounds _ _ hb' ha').2.trans
    rw [← min_mul_of_nonneg _ _ hr.le, min_comm b a, mul_assoc]

end UniqueCFT.Entropy.Sweep.Inner
end
