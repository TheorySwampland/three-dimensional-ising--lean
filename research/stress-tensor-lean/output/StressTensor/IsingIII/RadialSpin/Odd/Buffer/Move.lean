module

public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! An open separation between the inner and outer tests turns ambient
motion near zero into the radial semigroup near a positive time. Thus the
derivative is defined even for nonsmooth square-integrable tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ b c t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {F G : Ambient μ}

include hμ in
theorem move_buffer (ht : 0 ≤ b + t)
    (hF : F ∈ localSpace μ (inside (Real.exp (-b)))) (hG : G ∈ localSpace μ (outside 1)) :
    ⟪move hcf.1 t F, G⟫ =
      ⟪S hcf.1 (b + t) (shell hcf.1 (Real.exp (-b)) F), shell hcf.1 1 G⟫ := by
  have hi := move_inside hcf.1 hF (-b)
  rw [neg_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hi
  have he : move hcf.1 t F = move hcf.1 (b + t) (move hcf.1 (-b) F) := by
    rw [← move_add, add_comm b t, add_neg_cancel_right]
  rw [he, separation hμ hcf _ (inward hcf.1 ht hi) _ hG, shell_apply, Real.log_exp,
    S_project hμ hcf ht hi, shell_apply, Real.log_one, move_zero]
  rfl

include hμ in
theorem move_slope (hb : 0 < b)
    (hF : F ∈ localSpace μ (inside (Real.exp (-b)))) (hG : G ∈ localSpace μ (outside 1)) :
    HasDerivAt (fun t => ⟪move hcf.1 t F, G⟫) (-(slope hcf.1 b F G)) 0 := by
  have hs := ((S_contDiffAt hμ hcf hb).differentiableAt (by norm_num)).hasDerivAt
  have hd : HasDerivAt (fun t => S hcf.1 (b + t)) (deriv (S hcf.1) b) 0 := by
    simpa only [Function.comp_def, one_smul] using
      hs.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add b) (add_zero b).symm
  have hpair := (hd.clm_apply (hasDerivAt_const 0 (shell hcf.1 (Real.exp (-b)) F))).inner ℝ
    (hasDerivAt_const 0 (shell hcf.1 1 G))
  simp only [map_zero, add_zero, inner_zero_right, zero_add] at hpair
  rw [slope, neg_neg]
  apply hpair.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (neg_neg_of_pos hb)] with t ht
  exact move_buffer hμ hcf (by linarith only [ht]) hF hG

include hμ in
/-- Any two admissible positive time gaps give the same slope. -/
theorem slope_independent (hb : 0 < b) (hc : 0 < c)
    (hF : F ∈ localSpace μ (inside (Real.exp (-b))))
    (hF' : F ∈ localSpace μ (inside (Real.exp (-c)))) (hG : G ∈ localSpace μ (outside 1)) :
    slope hcf.1 b F G = slope hcf.1 c F G :=
  neg_injective ((move_slope hμ hcf hb hF hG).unique (move_slope hμ hcf hc hF' hG))

end StressTensor.IsingIII.RadialSpin.Odd
end
