module

public import UniqueCFT.Entropy.WordTest
public import UniqueCFT.Geometry.Wedge.Net
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-!
# Comparing inclusion increments on opposite sides of a cut

It suffices to compare the finite-side differences before taking either
supremum. The test realizing a large difference does not have to be
chosen uniformly in the cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q R S X : VonNeumannAlgebra H}

theorem chargeAt_le_of_mixed
    (h : ∀ F, Factor F → F ≤ X →
      mutualInfo Ω F Q + mutualInfo Ω F R ≤ mutualInfo Ω F S + mutualInfo Ω F P) :
    chargeAt Ω P Q X ≤ chargeAt Ω R S X := by
  apply chargeAt_le
  intro F hf hx
  exact (ENNReal.ofReal_le_ofReal (by
    linarith only [h F hf hx] : mutualInfo Ω F Q - mutualInfo Ω F P ≤
      mutualInfo Ω F S - mutualInfo Ω F R)).trans (change_le hf hx Ω R S)

theorem chargeAt_le_of_midpoint
    (h : ∀ F, Factor F → F ≤ X →
      2 * mutualInfo Ω F Q ≤ mutualInfo Ω F R + mutualInfo Ω F P) :
    chargeAt Ω P Q X ≤ chargeAt Ω Q R X :=
  chargeAt_le_of_mixed fun F hf hx => by simpa only [two_mul] using h F hf hx

theorem chargeAt_le_of_convex {M : ℝ → VonNeumannAlgebra H}
    (h : ∀ F, Factor F → F ≤ X →
      ConvexOn ℝ (Icc (-1) 1) (fun s : ℝ => mutualInfo Ω F (M s))) :
    chargeAt Ω (M 1) (M 0) X ≤ chargeAt Ω (M 0) (M (-1)) X := by
  apply chargeAt_le_of_midpoint
  intro F hf hx
  have hm := (h F hf hx).2 (left_mem_Icc.mpr (by norm_num))
    (right_mem_Icc.mpr (by norm_num))
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1/2 : ℝ)*(-1)+(1/2)*1=0 by norm_num] at hm
  linarith only [hm]

theorem opposite_cut_le {N : Net H} {f : Profile}
    (h : ∀ F, Factor F → F ≤ X →
      ConvexOn ℝ (Icc (-1) 1) (fun s : ℝ => mutualInfo Ω F (N.cut (s • f)))) :
    chargeAt Ω (N.cut f) (N.cut 0) X ≤ chargeAt Ω (N.cut 0) (N.cut (-f)) X := by
  simpa only [one_smul, zero_smul, neg_smul] using
    chargeAt_le_of_convex (M := fun s : ℝ => N.cut (s • f)) h

end UniqueCFT.Entropy.PulseWord.Algebra
end
