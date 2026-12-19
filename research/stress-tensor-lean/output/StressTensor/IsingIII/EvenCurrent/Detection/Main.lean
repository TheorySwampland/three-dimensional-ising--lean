module

public import StressTensor.IsingIII.EvenCurrent.Detection.Plane
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Span.Main
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Square.Main

/-! A single highest polarization detects a symmetric trace-free
covariant tensor of any positive rank. Only proper rotations enter. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial StressTensor.Unitarity StressTensor.Separation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {m : ℕ} {Q : Rank.Index m → Space μ}

/-- Vanishing of the circular polarization annihilates the highest
coefficient on the full real span of the components. -/
private theorem highest_span_zero (hc : Rank.Covariant hμ Q)
    (hz : ∀ F : Space μ →L[ℝ] ℝ, polar Q ![1, -Complex.I, 0] F = 0)
    (F : Space μ →L[ℝ] ℝ) (x : Rank.componentSpan Q) : highest hμ m F x.val = 0 := by
  refine Rank.component_induction Q (fun y => highest hμ m F y.val = 0) ?_ ?_ ?_ ?_ x
  · intro v
    change highest hμ m F (Q v) = 0
    rw [highest_eq hμ hc, hz, mul_zero]
  · rw [Submodule.coe_zero, map_zero]
  · intro y z hy hz'
    rw [Submodule.coe_add, map_add, hy, hz', add_zero]
  · intro r y hy
    rw [Submodule.coe_smul, map_smul, hy, smul_zero]

/-- A nontrivial component span contains a unit vector in the maximal
frequency plane. Its own inner product detects that frequency. -/
theorem zero_of_polar (hm : 1 ≤ m) (hs : Rank.Symmetric Q) (ht : Rank.Tracefree Q)
    (hc : Rank.Covariant hμ Q)
    (hz : ∀ F : Space μ →L[ℝ] ℝ, polar Q ![1, -Complex.I, 0] F = 0) :
    Q = 0 := by
  funext v
  change Q v = 0
  by_contra hn
  have hv : Rank.component Q v ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have : Nontrivial (Rank.componentSpan Q) := nontrivial_of_ne _ _ hv
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨A, ha, hX, _⟩ := Rank.span_angular hμ hc
  obtain ⟨u, hu, hxx⟩ := exists_casimir_weight A hp
    (Rank.span_casimir ha (Rank.casimir_symmetric hs ht))
  have hw := hX (A.X u)
  rw [hxx, Submodule.coe_smul] at hw
  have he := highest_plane hμ (m := m) (hX u) hw (innerSL ℝ u.val)
  rw [highest_span_zero hμ hc hz, highest_span_zero hμ hc hz, mul_zero, mul_zero, sub_zero] at he
  have hr := congrArg Complex.re he
  have hu' : ‖u.val‖ = 1 := hu
  simp [Complex.mul_re, innerSL_apply_apply, hu'] at hr
  exact hp.ne hr

end StressTensor.IsingIII.EvenCurrent
