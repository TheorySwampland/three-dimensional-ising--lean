module

public import UniqueCFT.Lattice.Loop.ForceSaved
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Parameter accounting for the two physical first variations.
The coefficient of the arm error is separated from the prices which
determine the allowable speed of angular transport. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

def angularCost (P : AngularProfile) (A : ℝ) := discFactor P.α P.a P.b * (64*A)

def angularCap (P : AngularProfile) (K : ℝ) := discFactor P.α P.a P.b * (K+1)

def errorCost (P : AngularProfile) (X A : ℝ) :=
  2 * radialError P X A + P.v * (jumpConstant * angularCost P A)

/-- The constants of the far-arm comparison, the already bounded
strip profile, and the numerical inequalities on the chosen profile. -/
structure FilletBudget (ν : CriticalState) (P : AngularProfile) (C : ℝ) where
  c : ℝ
  D : ℝ
  K : ℝ
  A : ℝ
  X : ℝ
  d : ℝ
  edge : 0 < c
  inside : c ≤ 1
  length : 0 ≤ D
  annulus : 0 ≤ K
  loss : 0 ≤ A
  strip : ∀ u, pairReading ν P.α u ∈ Icc 0 X
  power : P.p ≤ 1/12
  small : P.η ^ (1/12 : ℝ) ≤ P.p
  reserved : freeCost K c + 2 ≤ C
  gain : 0 < d
  speed_work : d + P.v * workPrice P ≤ π
  speed_cap : d + P.v * capPrice c (angularCap P K) ≤ 2 * capConstant P

namespace FilletBudget

variable {ν : CriticalState} {P : AngularProfile} {C F : ℝ}

theorem wedges (x : FilletBudget ν P C) (hr : Reserve P.p C P.η)
    (ha : FarArmBound ν P.α (2*P.η) x.c x.D x.K x.A)
    (hu : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    (hg : Shoulder.Balance (planeEntropy ν) P.η) :
    WedgeBound ν P x.c (angularCap P x.K) (angularCost P x.A) := by
  have he : 2 * P.η < π := by linarith only [hr.small,pi_gt_three]
  have hh : SingleBound ν P.α P.η x.c (x.K+1) (64*x.A) :=
    fun β hb => ha.single P.kernel he x.edge x.length x.annulus x.loss β
      ⟨hb.1,by linarith only [hb.1,hb.2]⟩
  exact SingleBound.square ν P hh hg hu x.edge (mul_nonneg (by norm_num) x.loss)

def pressure (x : FilletBudget ν P C) (hr : Reserve P.p C P.η)
    (ha : FarArmBound ν P.α (2*P.η) x.c x.D x.K x.A)
    (hu : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    (hf : ForceControl (planeForce ν) P.η F) (hg : Shoulder.Balance (planeEntropy ν) P.η)
    (hd : RadiusIdentity ν P) :
    PressureEstimate ν P C (1/32) (pairWork ν) (capMean ν P.α P.p) :=
  estimate ν P hf hg (by linarith only [hr.small,pi_gt_three]) x.power x.small x.edge x.inside
    (mul_nonneg (discFactor_pos _ _ _).le (add_nonneg x.annulus zero_le_one))
    (mul_nonneg (discFactor_pos _ _ _).le (mul_nonneg (by norm_num) x.loss))
    (x.wedges hr ha hu hg)
    (radialError_nonneg P ((x.strip 0).1.trans (x.strip 0).2) x.loss)
    (hd.saved ha x.edge x.inside x.length x.annulus x.loss hr x.power x.reserved hf hg x.strip)
    x.gain x.speed_work x.speed_cap

end FilletBudget
end UniqueCFT.Selection.Loop
end
