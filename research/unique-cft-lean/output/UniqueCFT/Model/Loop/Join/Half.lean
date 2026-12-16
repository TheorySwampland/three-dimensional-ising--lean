module

public import UniqueCFT.Model.Loop.Join.Limit
public import UniqueCFT.Selection.Loop.Join.Half
public import UniqueCFT.Lattice.Loop.WindowLimit
import Mathlib.Tactic.Positivity

/-! The retained straight profile and the actual work control the
disk-to-joint part. The enlarged measurement is tested by the same
signed-link estimate as at the physical contacts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Filter MeasureTheory Real Entropy Entropy.Sweep GNS.Spectrum Selection
open Selection.Loop Selection.Loop.Join Selection.FiniteArm
open Entropy.Repair.Join Entropy.Repair.Join.Half
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {P : AngularProfile}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {A q c C m : ℝ} {T k : ℕ → ℕ}

theorem window (j : Half)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii) (hs : Q.innerSupport)
    (ha : AngularProbe.ArmBudget ν P C) (hr : RetainedLimit ν P C t)
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i))) :
    VanishingMajorant iteratedTail (Q.law t) (referencePrice j Q (planeEntropy ν) t) := by
  obtain ⟨hp,hn⟩ := AngularProbe.referenceCost_small d hl hs ha hr he hw
  cases h : j.convex
  · refine hn.mono (.of_forall fun ij => .of_forall fun z => ?_)
    simp only [referencePrice,Half.signed,other,h,Bool.false_eq_true,ite_false,abs_neg,
      abs_of_pos (AngularProbe.inner_pos _ _),le_refl]
  refine hp.mono (.of_forall fun ij => .of_forall fun z => ?_)
  simp only [referencePrice,Half.signed,other,h,ite_true,
    abs_of_pos (AngularProbe.cap_pos _ _),le_refl]

theorem half_of_splice (h : FixedArmLimit hμ hR P.α t) (hα : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii) (hs : Q.innerSupport)
    (ha : AngularProbe.ArmBudget ν P C) (hr : RetainedLimit ν P C t)
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hu : SpliceControl hμ hR P.α) (hm : 1 ≤ m)
    (b : RepairAperture P) (hb : b.angle =ᶠ[atTop] (fun i => m * P.scale i))
    (j : Half) (hj : j.Sized) (ht : j.Matched) :
    VanishingMajorant iteratedTail (Q.law t) (halfPrice j Q d b t) := by
  have hi := (window j d hl hs ha hr he hw).const_mul (by positivity : 0 ≤ 4*m)
  apply VanishingMajorant.mono _ (half_bound Q d (planeExteriorDecay ν) j hj b t hm hb)
  exact VanishingMajorant.sum_range (count m) (fun i =>
    hi.add (h.join_of_splice hα hl (j.mark_aligned ht hm i) hm hb hu))

end UniqueCFT.FixedArmLimit
end
