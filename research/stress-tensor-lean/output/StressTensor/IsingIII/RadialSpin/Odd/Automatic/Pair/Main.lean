module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Pair.Bilinear
import Mathlib.Tactic.NormNum

/-! The energy-two level splits into primaries and derivatives of
energy-one primaries. Vanishing against their translated insertions
therefore detects primarity at energy three. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open Filter Set QFTInfra.Foundation UniqueCFT.Radial StressTensor.Unitarity StressTensor.Separation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ}

private theorem raised_pair_zero (hv : Mode hcf.1 d v)
    (hz : ∀ x, radius x < 1 → ⟪u, fieldAt hμ hcf.1 d v x⟫ = 0)
    (w : Point 2) {x : Point 2} (hx : radius x < 1) :
    ⟪u, fieldAt hμ hcf.1 (d+1) (descendant hμ hcf.1 d w v) x⟫ = 0 := by
  have hd := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt 0
    (fieldAt_derivative hμ hcf hv hx w)
  apply hd.unique
  apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => radius (x + t • w)) := by unfold radius; fun_prop
  filter_upwards [(hc.tendsto 0).eventually_lt_const (by simpa using hx : radius (x + (0:ℝ) • w) < 1)]
    with t ht
  exact hz _ ht

private theorem primary_one (hv : Mode hcf.1 1 v) :
    UniqueCFT.Radial.Primary hμ hcf.1 1 v := by
  refine ⟨hv, ?_⟩
  intro w hw z
  rw [descendant_nonpositive hμ hcf hw (by norm_num), inner_zero_right]

theorem primary_of_pair (hu : Mode hcf.1 3 u)
    (h2 : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 2 v →
      ∀ x, radius x < 1 → ⟪u, fieldAt hμ hcf.1 2 v x⟫ = 0)
    (h1 : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 1 v →
      ∀ x, radius x < 1 → ⟪u, fieldAt hμ hcf.1 1 v x⟫ = 0) :
    UniqueCFT.Radial.Primary hμ hcf.1 3 u := by
  refine ⟨hu, ?_⟩
  intro w hw z
  rw [show (3 : ℝ) - 1 = 2 by norm_num] at hw ⊢
  obtain ⟨G, hG⟩ := lift_derivative hμ hcf 2 z (innerSL ℝ u)
  simp only [innerSL_apply_apply] at hG
  have hk (v : Space μ) (hv : Mode hcf.1 2 v)
      (hz : ∀ x, radius x < 1 → ⟪u, fieldAt hμ hcf.1 2 v x⟫ = 0) : v ∈ G.ker := by
    change G v = 0
    rw [hG v hv]
    simpa only [fieldAt_zero] using
      raised_pair_zero hμ hcf hv hz z (x := 0) (by simp [radius_is_norm])
  rw [← hG w hw]
  change w ∈ G.ker
  refine mode_induction hμ hcf _ hw (fun v hv => hk v hv.mode (h2 v hv)) ?_
  intro v hv y
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hv ⊢
  apply hk
  · simpa only [one_add_one_eq_two] using descendant_mode hμ hcf hv y
  intro x hx
  simpa only [one_add_one_eq_two] using
    raised_pair_zero hμ hcf hv (h1 v (primary_one hμ hcf hv)) y hx

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
