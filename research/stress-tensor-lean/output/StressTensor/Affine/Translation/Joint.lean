module

public import StressTensor.Affine.Translation.Switch
public import StressTensor.Affine.Translation.Truncate

/-! Compression for an unbounded test on both physical noises. A
fourth moment of the low-mode approximation and a quadratic error
estimate suffice. The estimate is homogeneous in the test scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation
open Amplified (lowSplit)

variable {D : Finset Site} {κ : Type} [DecidableEq κ] {π : ↥D → κ}
    {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D}
    {u : Site → Point 2} {f g : Sample D → ℝ} {d A B C E R : ℝ}

theorem joint_test
    (hh : TestBound (lowSplit π) (prior ν D) (signal D b) (direction D b u 0)
      (masked D b S) d)
    (hu : L2Bound (Local.reportLaw (prior ν D) (masked D b S)) (score ν D b u 0) C)
    (hA : 0 < A) (hB : 0 ≤ B) (hR : 0 < R)
    (hl : ReadsLow π S g) (hm : Measurable g) (hg : MemLp g 2 (law ν D))
    (h₄ : IntegralBound (law ν D) (fun x => |g x|^4) ((B*A^2)^2))
    (he : L2Bound (law ν D) (f-g) (E*A)) :
    |∫ x, sampleScore ν b S u x * f x ∂law ν D| ≤ (R*d + C*(R⁻¹*B) + C*E)*A := by
  have hs : L2Bound (law ν D) (sampleScore ν b S u) C := hu.comp (observation_preserving ν b S)
  have hR' := mul_pos hR hA
  have ht : |∫ x, sampleScore ν b S u x * cutAt (R*A) (g x) ∂law ν D| ≤ d :=
    test_switched hh (f := fun x => cutAt (R*A) (g x))
      (fun i w z => congrArg _ (hl i w z)) ((measurable_cutAt _).comp hm)
      (fun x => cutAt_le hR' _)
  refine (pair_approx hs hg he (pair_truncated hs hm (by positivity) h₄ hR' ht)).trans_eq ?_
  field_simp

end StressTensor.Affine.Translation
end


