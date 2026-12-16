import IsingI.Boundary
import IsingI.BoxHit.Contradiction
import IsingI.Ordinary
import IsingI.Wall.Depth

open IsingI ConstructiveQFT.Model.Ising3D.ScalingLimit

#print axioms eq_zero_of_boundary_prod_zero
#print axioms eq_zero_of_boundary_compact_zero
#print axioms eq_zero_of_boundary_zero
#print axioms eq_of_boundary_eq
#print axioms exists_compact_tensor
#print axioms integrable_approach_compact
#print axioms BoxHit.exists_charge_bound
#print axioms BoxHit.exists_common_prefix_tail
#print axioms BoxHit.marked_of_legs
#print axioms uniformBubble_of_eventual_marked
#print axioms uniformBubble_of_marked
#print axioms uniformBubble_of_finite_hits
#print axioms uniformBubble_of_legs
#print axioms uniformBubble_of_layer

example (ν : CriticalState) (hw : IsingI.Wall.SmallField ν)
    (hlegs : ∀ K : ℝ, 0 < K → ∃ (b R : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ r ≥ R, wiredArm r ≤ K * Real.sqrt (BoxHit.density ν r) →
        ∀ t : ℝ, 0 ≤ t → WireBound.SingleLeg ν (WireBound.mag t) r b C ∧
          WireBound.DoubleLeg ν (WireBound.wire t) r b C)
    (hf : BoxHit.FoldHitComparison WireBound.wire) : UniformBubble ν :=
  uniformBubble_of_layer ν (IsingI.Wall.layer_bound_of_small_field ν hw) hlegs
    BoxHit.ordinaryComparison hf
