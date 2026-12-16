module

public import UniqueCFT.Entropy.Loop.Corner.Limit
public import UniqueCFT.Entropy.Loop.Corner.Pair
public import UniqueCFT.Entropy.Loop.Corner.Foot
public import UniqueCFT.Entropy.Loop.Corner.ProfileFirst
import Mathlib.Tactic.Linarith

/-! A strip with a long slant and a vertical continuation has four
projected pieces. Two complementary choices of the angle determine
the one-sided force without differentiating a polygon at a vertex. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real Filter Inner.Polygon
open scoped Topology

variable {S : Finset Site → ℝ} {M K s β : ℝ}

theorem force_pair (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    oneForce S s β + (1+sin β)*mass S (π/2-β) = stripCeiling S / 2 := by
  have h₁ := first_limit h he hK hh hs hb
  have h₂ := high_integral h he hK hh hs hb
  have h₃ := low_integral h hf he hK hh hs hb
  have h₄ := foot_limit h hf he hK hh hs hb
  have ht : Tendsto (fun T => stripRate S (2*T)) atTop
      (𝓝 (oneForce S s β + sin β * mass S (π/2-β) + mass S (π/2-β) +
        stripCeiling S / 2)) := by
    refine (((h₁.add h₂).add h₃).add h₄).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact cap_four h hs hb hT
  have hu := flatRead_integral_limit h hf he hK hh
  rw [integral_Lo_right h hf he hK hh,mul_div_cancel₀ _ two_ne_zero] at hu
  have hv := hu.comp (show Tendsto (fun T : ℝ => 2*T) atTop atTop from
    tendsto_id.const_mul_atTop two_pos)
  linarith only [tendsto_nhds_unique ht hv]

theorem one_force (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    IntegrableOn (fun y => rootCost S (left s β) (-point s β y)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), rootCost S (left s β) (-point s β y)) =
      stripCeiling S / 2 * (1-cos β) :=
  ⟨integrable_first h he hK hh hs hb,
    oneForce_of_pair hf (fun _ hs _ hb => force_pair h hf he hK hh hs hb) hs hb⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
