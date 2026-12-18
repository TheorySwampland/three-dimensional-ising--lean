module

public import StressTensor.Mirror.Coefficient

/-! The choice of extension in the coefficient construction is immaterial
on every local reading in the channel. In particular the designated
lattice template has coefficient exactly one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Scalar

open Filter QFTModel.Ising3D UniqueCFT.Mixing
open scoped Topology

variable {ν : CriticalState} {j : Unit.Channel} {S : Finset Site}
    {F : SpinConfiguration → ℝ} {c d δ ε : ℝ}

theorem matching (q : Scalar ν j δ) (hδ : 0 < δ)
    (hF : SpinLocal S F) (hk : Character j.frame F) : Matching ν j F (q.coeff F) := by
  obtain ⟨_, _, he⟩ := q.bound
  obtain ⟨_, h, hi, hr⟩ := (he.and ((inside_eventually S).and (eventually_gt_atTop (0:ℝ)))).exists
  exact Matching.of_residual hF hr hδ (h S F hF hk hi).2

variable (hd : 0 < d) (hl : ∀ᶠ t : ℝ in atTop, d ≤ t^3 * ‖forecast ν j.support t‖)

include hd hl

theorem identify (q : Scalar ν j δ) (hδ : 0 < δ)
    (hF : SpinLocal S F) (hk : Character j.frame F) (hm : Matching ν j F c) :
    q.coeff F = c :=
  Matching.unique hd hl (q.matching hδ hF hk) hm

theorem agree (q : Scalar ν j δ) (q' : Scalar ν j ε) (hδ : 0 < δ) (hε : 0 < ε)
    (hF : SpinLocal S F) (hk : Character j.frame F) :
    q.coeff F = q'.coeff F :=
  q.identify hd hl hδ hF hk (q'.matching hε hF hk)

theorem normalized (q : Scalar ν j δ) (hδ : 0 < δ) : q.coeff j.raw = 1 := by
  apply q.identify hd hl hδ j.support j.character
  refine ⟨reading ν j.support, reading_ae ν j.support, ?_⟩
  simp [forecast]

end StressTensor.Mirror.Scalar
end
