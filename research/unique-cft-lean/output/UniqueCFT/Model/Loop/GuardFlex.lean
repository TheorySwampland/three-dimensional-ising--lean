module

public import UniqueCFT.Model.Loop.GuardOpening
public import UniqueCFT.Model.Loop.GateOpening
public import UniqueCFT.Model.Loop.OuterPort
public import UniqueCFT.Lattice.Collar.Flex
public import UniqueCFT.Lattice.Curve.RegionInner
public import UniqueCFT.Lattice.Curve.Arm
import Mathlib.Tactic.Linarith

/-! The collar's terminal groups give the four-corner identities for
both the annular and whole-disk openings. The two movable thresholds
change none of the opening data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Metric Narrow Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.Curve GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Sweep.Curve.LineCut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {p : LineCut} {a b : ℝ} {A U V : Set ℂ}

theorem flex_inner_wing (h : p.Bend a b) (i : Bool) :
    (p.flex h).gate.inner.wing i = p.gate.inner.wing i :=
  congrArg interior (flex_wing h i)

theorem flex_opening (h : p.Bend a b) (ho : p.gate.inner.OpeningDual M A U V) :
    (p.flex h).gate.inner.OpeningDual M A U V := by
  refine ⟨?_,?_,?_,ho.hole,ho.opened,ho.full⟩
  · intro i
    rw [flex_inner_wing]
    exact ho.wing i
  · rw [flex_inner_wing]
    exact ho.left
  rw [flex_inner_wing]
  exact ho.right

theorem GateOpening.flex (he : GateOpening M p) (h : p.Bend a b) :
    GateOpening M (p.flex h) :=
  ⟨he.group,he.earlier,flex_opening h he.opening⟩

end Entropy.Sweep.Curve.LineCut

namespace Geometry.Collar.Band.Size

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {ξ τ : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p ξ μ} {hR : IsWightmanReconstruction μ R}
    {s r t η u ρ δ a : ℝ} {U V : Set ℂ}
    (g : Size s r t η u ρ δ) (h : FixedArmLimit hμ hR α τ)

theorem pad_windows (k : ℕ) :
    Windows (g.plan.base k) (g.plan.piece false k) (g.plan.piece true k) := by
  have hl : 0 ≤ 3*ρ := mul_nonneg (by norm_num) g.width_pos.le
  have hw := (Windows.arm ρ hl hl).frame (g.axis (side k))
    (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
  change Windows (g.go r ρ (side k) ⁻¹' ball 0 ρ) _ _ at hw
  rw [g.go_disk] at hw
  exact hw

theorem inner_pad (k : ℕ) : g.plan.gate.inner.base k = g.plan.base k :=
  (g.pad_windows k).base.interior_eq

theorem inner_outer_pad (k : ℕ) (i : Bool) :
    g.plan.gate.inner.piece i k = g.plan.piece i k := by
  cases i
  · exact (g.pad_windows k).left.interior_eq
  exact (g.pad_windows k).right.interior_eq

include h

theorem pad_regular (k : ℕ) :
    RegularUnions (planeNet (completedGround hμ hR).net) (g.plan.gate.inner.base k)
      (g.plan.gate.inner.piece false k) (g.plan.gate.inner.piece true k) := by
  rw [g.inner_pad,g.inner_outer_pad,g.inner_outer_pad]
  have hl : 0 ≤ 3*ρ := mul_nonneg (by norm_num) g.width_pos.le
  have hw := h.outer_arms g.width_pos hl hl (g.axis (side k))
    (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
  change RegularUnions _ (g.go r ρ (side k) ⁻¹' ball 0 ρ) _ _ at hw
  rw [g.go_disk] at hw
  exact hw

theorem plan_groups :
    (∀ k < g.plan.gate.inner.count, ExactUnions (planeNet (completedGround hμ hR).net)
      (g.plan.gate.inner.base k) (g.plan.gate.inner.piece false k)
        (g.plan.gate.inner.piece true k)) ∧
    (∀ k < g.plan.gate.inner.count, 0 < k →
      ExactUnions (planeNet (completedGround hμ hR).net) (collect g.plan.gate.inner.base k)
        (collect (g.plan.gate.inner.piece false) k) (collect (g.plan.gate.inner.piece true) k)) := by
  refine GNS.gate_exact g.valid.cuts.inner (g.regions.boundary g.seam) ?_
    (fun k _ => g.pad_regular h k)
  intro k _
  rw [g.inner_pad,g.inner_outer_pad,g.inner_outer_pad]
  exact g.pad_windows k

theorem plan_opening (ha : 0 < a) (hρ : a < ρ) (hs : r-a/8 ≤ s)
    (hp : Opened (planeNet (completedGround hμ hR).net) r t u a ρ) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) g.plan := by
  have he : ExactUnions (planeNet (completedGround hμ hR).net) (base s r t η)
      (Band.openWing s r t η false) (Band.openWing s r t η true) :=
    ⟨h.guard_exact g.toValid,h.guard_side_exact g.toValid false,
      h.guard_side_exact g.toValid true,h.guard_both_exact g.toValid⟩
  obtain ⟨he₁,he₂⟩ := g.plan_groups h
  refine ⟨he₁,he₂,?_⟩
  have hw : Windows g.plan.B g.plan.U g.plan.V := g.windows
  rw [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq]
  exact g.radial_plan.opening_dual hμ hR ha hρ
    ((ball_subset_ball hs).trans (ball_base _ _ _ _)) hw hp he

theorem outer_opening (d : AcrossDisk r t u ρ U V) (ha : 0 < a) (hρ : a < ρ)
    (hw : Windows (ball 0 r) U V)
    (hp : Opened (planeNet (completedGround hμ hR).net) r t u a ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 r) U V) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) (g.outer U V) := by
  obtain ⟨he₁,he₂⟩ := g.plan_groups h
  refine ⟨he₁,he₂,?_⟩
  have hw' : Windows (g.outer U V).B (g.outer U V).U (g.outer U V).V := hw
  rw [hw'.base.interior_eq,hw'.left.interior_eq,hw'.right.interior_eq]
  exact (g.radial_outer d).opening_dual hμ hR ha hρ
    (ball_subset_ball (by linarith only [ha] : r-a/8 ≤ r)) hw hp he

end Geometry.Collar.Band.Size
end UniqueCFT
end
