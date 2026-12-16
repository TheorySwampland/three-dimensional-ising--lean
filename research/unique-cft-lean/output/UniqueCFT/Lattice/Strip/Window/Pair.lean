module

public import UniqueCFT.Lattice.PlaneConvergence
public import UniqueCFT.Entropy.Mutual.Plane

/-! Separated finite pairs in the critical plane.

For each fixed pair we may choose a box containing both parts, as far
out as needed for the finite information to approximate its limit. No
uniform convergence in the size or the position of the pair is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Mutual QFTModel.Ising3D

/-- Two disjoint regions. Their sizes may vary along a sequence. -/
structure Pair where
  first : Finset PlaneSite
  second : Finset PlaneSite
  disjoint : Disjoint first second

namespace Pair

variable (p : Pair)

def cost (ν : CriticalState) := cmi (planeEntropy ν) p.first ∅ p.second

def joint (m : ℕ) := finiteJoint (planeBoxLaw m) (planeBox m) p.disjoint

def fits (m : ℕ) := p.first ∪ p.second ⊆ planeBox m

theorem positive (m : ℕ) : (p.joint m).PosSemidef :=
  finiteJoint_posSemidef _ _ _

theorem trace_one (m : ℕ) : (p.joint m).trace = 1 :=
  trace_finiteJoint _ _ _

theorem eventually_fits : ∀ᶠ m in atTop, p.fits m :=
  tendsto_planeBox.eventually (eventually_ge_atTop _)

theorem tendsto_cost (ν : CriticalState) :
    Tendsto (fun m => info (p.joint m)) atTop (𝓝 (p.cost ν)) := by
  refine (tendsto_planeBoxCmi ν p.first ∅ p.second).congr' ?_
  filter_upwards [p.eventually_fits] with m hm
  exact cmi_finiteEntropy_eq_info _ _ p.disjoint hm

theorem cost_nonneg (ν : CriticalState) : 0 ≤ p.cost ν :=
  ge_of_tendsto' (p.tendsto_cost ν) fun m => info_nonneg (p.positive m) (p.trace_one m)

theorem cost_le (ν : CriticalState) {C : ℝ}
    (hb : ∀ᶠ m in atTop, ProductBound (p.joint m) C) : p.cost ν ≤ Real.log C :=
  le_of_tendsto (p.tendsto_cost ν) <| hb.mono fun m hm => hm.info_le (p.positive m) (p.trace_one m)

end Pair

/-- A common bound on each sufficiently large box for all sufficiently
late pairs. The threshold in the inner limit can vary with the pair. -/
def Controlled (P : ℕ → Pair) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ᶠ m in atTop, ProductBound ((P n).joint m) C

variable {P : ℕ → Pair} {C ε : ℝ}

/-- On a chosen subsequence, take the box size far enough to meet all
fixed-index requirements, including the domination and the error. -/
theorem thresholds (ν : CriticalState) (hε : 0 < ε)
    (hb : ∀ n, ∀ᶠ m in atTop, ProductBound ((P n).joint m) C) :
    ∃ b : ℕ → ℕ, ∀ n m, b n ≤ m → (P n).fits m ∧ ProductBound ((P n).joint m) C ∧
      |info ((P n).joint m) - (P n).cost ν| < ε := by
  have h (n : ℕ) : ∀ᶠ m in atTop, (P n).fits m ∧ ProductBound ((P n).joint m) C ∧
      |info ((P n).joint m) - (P n).cost ν| < ε := by
    filter_upwards [(P n).eventually_fits, hb n, Metric.tendsto_nhds.mp
      ((P n).tendsto_cost ν) ε hε] with m hm h₁ h₂
    exact ⟨hm, h₁, by rwa [Real.dist_eq] at h₂⟩
  choose b h' using fun n => eventually_atTop.mp (h n)
  exact ⟨b, h'⟩

end UniqueCFT.StripWindow
end
