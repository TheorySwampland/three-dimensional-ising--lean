module

public import UniqueCFT.Model.Loop.Radial
import Mathlib.Tactic.Linarith

/-! Realizations of the synchronized aperture family. The first one
cuts the guarded annulus. The second accepts arbitrary exterior wings
that sit on opposite sides of the two radial lines. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band.Size

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve GNS.Spectrum Set Metric Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {v ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p ξ μ}
    {hR : IsWightmanReconstruction μ R} {s r t η u a ρ δ : ℝ}
    {U V E : Set ℂ}
    (g : Size s r t η u ρ δ) (h : FixedArmLimit hμ hR α v)

include h g

theorem guard_cut (ha : 0 < a) (hρ : ρ ∈ levels a) (hs : r-a/8 ≤ s)
    (hf : OffSeam (Band.openWing s r t η false ∪ Band.openWing s r t η true ∪ base s r t η) E) :
    ∃ P, RadialCut (planeNet (completedGround hμ hR).net) r t u a ρ
      (base s r t η) (Band.openWing s r t η false) (Band.openWing s r t η true) E P := by
  have H := levels_bend (p := g.plan) ha hρ rfl
  refine ⟨g.plan.flex H,g.flex_valid H,g.flex_regions H,g.seam,rfl,rfl,rfl,
    ⟨g.plan,H,g.radial_plan,rfl,
      ((g.wing_open false).union (g.wing_open true)).union g.base_open,hf⟩,
    fun hρ' hp => (g.plan_opening h ha hρ' hs hp).flex H,?_⟩
  intro allowed accept hq k _
  exact .terminal (g.axis (side k)) (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
    g.width_pos hq (g.go_disk r ρ (side k)).symm Subset.rfl Subset.rfl

theorem exterior_cut (ha : 0 < a) (hρ : ρ ∈ levels a) (d : AcrossDisk r t u ρ U V)
    (hw : Windows (ball 0 r) U V)
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (hf : OffSeam (U ∪ V ∪ ball 0 r) E)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 r) U V) :
    ∃ P, RadialCut (planeNet (completedGround hμ hR).net) r t u a ρ
      (ball 0 r) U V E P := by
  have H := levels_bend (p := g.outer U V) ha hρ rfl
  refine ⟨(g.outer U V).flex H,g.outer_flex_valid d H,g.outer_flex_regions d H hu hv,
    g.seam,rfl,rfl,rfl,⟨g.outer U V,H,g.radial_outer d,rfl,
      (hw.left.union hw.right).union hw.base,hf⟩,
    fun hρ' hp => (g.outer_opening h d ha hρ' hw hp he).flex H,?_⟩
  intro allowed accept hq k _
  exact .terminal (g.axis (side k)) (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
    g.width_pos hq (g.go_disk r ρ (side k)).symm Subset.rfl Subset.rfl

end UniqueCFT.Geometry.Collar.Band.Size
end
