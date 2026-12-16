module

public import UniqueCFT.Lattice.Loop.Splice.Inward.TightValid
public import UniqueCFT.Model.Loop.GuardFlex

/-! The first local observation is the trimmed inward contact, and
the second is a rigid copy of an ordinary disk with two straight
arms. There is exactly one nonempty proper prefix. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Curve Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {q : NormalizationTest} {μ : FieldLaw} {ξ t : ℕ → ℝ}
    {R : WightmanFamily 2} {α a x y : ℝ} {hμ : IsSubsequentialScalingLimit ν q ξ μ}
    {hR : IsWightmanReconstruction μ R} (p : Track)

theorem finger_windows : Windows p.pad (p.finger false) (p.finger true) := by
  have he : 0 ≤ 3*p.ρ := mul_nonneg (by norm_num) p.size.le
  exact (Windows.arm p.ρ he he).frame p.axis p.offset

theorem finger_regular (h : FixedArmLimit hμ hR α t) :
    RegularUnions (planeNet (completedGround hμ hR).net)
      (interior p.pad) (interior (p.finger false)) (interior (p.finger true)) := by
  rw [p.finger_windows.base.interior_eq,p.finger_windows.left.interior_eq,
    p.finger_windows.right.interior_eq]
  have he : 0 ≤ 3*p.ρ := mul_nonneg (by norm_num) p.size.le
  exact h.outer_arms p.size he he p.axis p.offset

theorem tight_stations (h : FixedArmLimit hμ hR α t)
    (hc : ExactUnions (planeNet (completedGround hμ hR).net)
      (interior p.core) (interior (p.tight false)) (interior (p.tight true)))
    (k : ℕ) :
    ExactUnions (planeNet (completedGround hμ hR).net)
      (p.tightPlan.gate.inner.base k) (p.tightPlan.gate.inner.piece false k)
      (p.tightPlan.gate.inner.piece true k) := by
  cases k
  · exact hc
  exact GNS.regular_exact (p.finger_regular h)

private theorem first_only (A : ℕ → Set ℂ) : collect A 1 = A 0 := by
  ext z
  simp [collect]

theorem tight_earlier (h : FixedArmLimit hμ hR α t)
    (hc : ExactUnions (planeNet (completedGround hμ hR).net)
      (interior p.core) (interior (p.tight false)) (interior (p.tight true)))
    (k : ℕ) (hk : k < p.tightPlan.gate.inner.count) (h₀ : 0 < k) :
    ExactUnions (planeNet (completedGround hμ hR).net)
      (collect p.tightPlan.gate.inner.base k) (collect (p.tightPlan.gate.inner.piece false) k)
      (collect (p.tightPlan.gate.inner.piece true) k) := by
  change k < 2 at hk
  obtain rfl : k = 1 := by omega
  rw [first_only,first_only,first_only]
  exact p.tight_stations h hc 0

theorem tight_gate_of_opening (H : p.tightPlan.Bend x y) (h : FixedArmLimit hμ hR α t)
    (hc : ExactUnions (planeNet (completedGround hμ hR).net)
      (interior p.core) (interior (p.tight false)) (interior (p.tight true)))
    (ho : p.tightPlan.gate.inner.OpeningDual (planeNet (completedGround hμ hR).net)
      (interior p.tightPlan.B) (interior p.tightPlan.U) (interior p.tightPlan.V)) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) (p.tightPlan.flex H) :=
  LineCut.GateOpening.flex
    ⟨fun k _ => p.tight_stations h hc k,p.tight_earlier h hc,ho⟩ H

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
