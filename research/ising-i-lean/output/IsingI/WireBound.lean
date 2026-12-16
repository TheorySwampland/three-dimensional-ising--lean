module

public import IsingI.WireBound.Limit
import IsingI.Shell
import IsingI.Harnack

/-! Long legs for a wired box and for a pair of independently wired boxes. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit BoxHit

/-- A single arm estimate at the initial scale gives both long-leg
comparisons with constants common to all qualifying radii and all wire
strengths. The comparison uses the original finite lattice domain. -/
theorem exists_leg (ν : CriticalState) (K : ℝ) (hK : 0 < K) :
    ∃ (b R : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ r ≥ R, wiredArm r ≤ K * Real.sqrt (density ν r) →
        ∀ t : ℝ, 0 ≤ t → SingleLeg ν (mag t) r b C ∧ DoubleLeg ν (wire t) r b C :=
  exists_leg_of_inputs ν K (Harnack.exists_comparison ν)
    (fun ε hε => Shell.goodShell ν K ε hK hε)

end IsingI.WireBound
end
