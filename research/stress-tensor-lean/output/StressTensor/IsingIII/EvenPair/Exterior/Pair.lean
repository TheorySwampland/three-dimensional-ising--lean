module

public import StressTensor.IsingIII.EvenPair.Exterior.Basic
public import StressTensor.IsingIII.EvenPair.Tensor.Action
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Local
import StressTensor.Shear.Matrix.Single
import Mathlib.Tactic.Ring

/-! Exterior pairings survive the two separate sphere projections.
We approximate only the exterior reading by bounded tests. Both inputs
of the local tensor product may be unbounded L² readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Exterior

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII StressTensor.IsingIII.EvenPair
open scoped Topology InnerProductSpace
open StressTensor.IsingIII.RadialSpin
open StressTensor.IsingIII.EvenPair.Tensor (Comparison)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {h u C D Δ : ℝ} {U V : Set (Point 2)}

private theorem pair_inner (c : Comparison μ U V C)
    (f : localSpace μ U) (g : localSpace μ V) {Z : Ambient μ} (hb : Bounded Z) :
    ⟪Z, (c.pair f g).val⟫_ℝ = Odd.bind Z f.val g.val := by
  rw [Odd.bind_integral hb, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [c.pair_ae f g] with ω h
  rw [Real.inner_apply, h]
  ring

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (X Y : Plane.Place) (hh : 0 < h) (hu : h ≤ u) (hxy : 4*u < dist X Y)
    (c : Comparison μ (insideAt (Plane.join 0 X) h) (insideAt (Plane.join 0 Y) h) C)
    (b : Comparison μ (insideAt (Plane.join 0 X) u) (insideAt (Plane.join 0 Y) u) D)

include hμ hcf hh hu hxy

private theorem project_read
    (f : localSpace μ (insideAt (Plane.join 0 X) h)) {g Z : Ambient μ}
    (hg : g ∈ localSpace μ (insideAt (Plane.join 0 Y) u))
    (hZ : Z ∈ localSpace μ (outsideAt (Plane.join 0 X) u)) (hb : Bounded Z) :
    Odd.bind Z (shellMap μ X h u f).val g = Odd.bind Z f.val g := by
  rw [Odd.bind_middle_inner hb, Odd.bind_middle_inner hb, shellMap_apply]
  exact (Shear.Element.project_pair hμ hcf (hh.trans_le hu)
    (localSpace_mono μ (inside_mono X hu) f.property)
    (Joint.Probe.packet_local (μ := μ) hb hZ
      (localSpace_mono μ (left_exterior X Y (hh.trans_le hu) hxy) hg))).symm

/-- First project the right input while the left input is on its
outer shell, then move the left shell back to the original reading. -/
theorem pair_projection
    (f : localSpace μ (insideAt (Plane.join 0 X) h))
    (g : localSpace μ (insideAt (Plane.join 0 Y) h))
    {E : Set (Point 2)} (hX : E ⊆ outsideAt (Plane.join 0 X) u)
    (hY : E ⊆ outsideAt (Plane.join 0 Y) u) {Z : Ambient μ} (hZ : Z ∈ localSpace μ E) :
    ⟪Z, (b.pair (shellMap μ X h u f) (shellMap μ Y h u g)).val⟫_ℝ =
      ⟪Z, (c.pair f g).val⟫_ℝ := by
  refine Joint.Probe.test_bounded ?_ hZ
  intro W hW hb
  have hW' : Bounded W := hb
  have h₁ := project_read hμ hcf Y X hh hu (hxy.trans_eq (dist_comm X Y)) g
    (shellMap μ X h u f).property (localSpace_mono μ hY hW) hW'
  have h₂ := project_read hμ hcf X Y hh hu hxy f
    (localSpace_mono μ (inside_mono Y hu) g.property) (localSpace_mono μ hX hW) hW'
  rw [pair_inner b _ _ hW', pair_inner c _ _ hW', Odd.bind_swap hW', h₁,
    Odd.bind_swap hW' g.val, h₂]

/-- Equality of the two pairings on the whole Hilbert space of the
joint record, tested on an arbitrary common exterior region. -/
theorem act_pairing
    (w : localSpace μ (insideAt (Plane.join 0 X) h ∪ insideAt (Plane.join 0 Y) h))
    {E : Set (Point 2)} (hX : E ⊆ outsideAt (Plane.join 0 X) u)
    (hY : E ⊆ outsideAt (Plane.join 0 Y) u) {Z : Ambient μ} (hZ : Z ∈ localSpace μ E) :
    ⟪Z, (c.act b (shellMap μ X h u) (shellMap μ Y h u) w).val⟫_ℝ =
      ⟪Z, w.val⟫_ℝ := by
  let A := c.act b (shellMap μ X h u) (shellMap μ Y h u)
  let B (r : ℝ) := (innerSL ℝ Z).comp
    (localSpace μ (insideAt (Plane.join 0 X) r ∪ insideAt (Plane.join 0 Y) r)).subtypeL
  have he : (B u).comp A = B h := by
    refine c.ext ?_
    intro f g
    rw [ContinuousLinearMap.comp_apply, show A (c.pair f g) = _ from
      c.act_pair b (shellMap μ X h u) (shellMap μ Y h u) f g]
    exact pair_projection hμ hcf X Y hh hu hxy c b f g hX hY hZ
  exact DFunLike.congr_fun he w

#check @pair_projection
#print axioms pair_projection
#check @act_pairing
#print axioms act_pairing

end StressTensor.IsingIII.EvenPair.Exterior
end
