module

public import UniqueCFT.Lattice.Record.Layers
public import UniqueCFT.Lattice.Record.Product
import UniqueCFT.Lattice.ExternalField.Separated
import UniqueCFT.Entropy.PlaneRestriction

/-!
# Uniform domination at positive separation

The shape of the near endpoint is arbitrary. Its diameter need only be a
bounded multiple of the separation scale. The far endpoint may extend
all the way to the boundary of the free box. No lower bound on the box
size or on any probability of the conditioning record is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy Entropy.Mutual

/-- A single geometric bound on the inner levels suffices for both
shell comparisons. -/
theorem exists_layers_bound (ν : CriticalState) (d : ℕ) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ {n : ℕ} {k : Finset PlaneSite} (P : Layers n k) (o : Site),
      b ≤ P.scale →
      (∀ x : Site, P.height x ≤ 6 * P.scale → latticeRadius (x - o) ≤ d * P.scale) →
      ∀ p : Pattern k, ProductBound
        (finiteJoint (planePinnedLaw P.pins p) (planeBox n \ k) P.layout.disjoint) C := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν (d + 1) (Nat.succ_pos _)
  refine ⟨b, C * C, hb, one_le_mul_of_one_le_of_one_le hC hC, ?_⟩
  intro n k P o hr hbox p
  have hc (x : Site) (hx : P.height x ≤ 6 * P.scale) :
      latticeRadius (x - o) ≤ (d+1) * P.scale :=
    (hbox x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ d))
  refine P.layout.productBound p P.shells_sub P.leftCut P.rightCut
    ⟨hC, h _ o _ hr _ _ ?_ P.shell_distance⟩ ⟨hC, h _ o _ hr _ _ ?_ P.strip_distance⟩
  · intro i hi
    apply hc
    have := P.shells_height hi
    omega
  · intro i hi
    apply hc
    have := P.left_height hi
    omega

/-- Every pinned free-box state admits a product upper bound on two
separated sets of plane sites. Only the diameter-to-distance parameter
d enters the constants. -/
theorem exists_separated_productBound (ν : CriticalState) (d : ℕ) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (n : ℕ) (k : Finset PlaneSite) (hk : k ⊆ planeBox n) (p : Pattern k)
        (o : Site) (R : ℕ), b ≤ R →
      ∀ (U V : Finset PlaneSite), U ⊆ planeBox n \ k → V ⊆ planeBox n \ k →
      (∀ u ∈ U, latticeRadius (planeEmbed u - o) ≤ d * R) →
      (∀ u ∈ U, ∀ v ∈ V, 7 * R ≤ latticeRadius (planeEmbed v - planeEmbed u)) →
      ∀ hd : Disjoint U V,
      ProductBound (finiteJoint (planePinnedLaw hk p) (planeBox n \ k) hd) C := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_layers_bound ν (d + 6)
  refine ⟨b, C, hb, hC, ?_⟩
  intro n k hk p o R hr U V hU hV hu hv hd
  have hR : 0 < R := hb.trans hr
  let P : Layers n k := ⟨hk, Height.distance U (7 * R), R, hR⟩
  have hbox (x : Site) (hx : P.height x ≤ 6 * P.scale) :
      latticeRadius (x - o) ≤ (d + 6) * P.scale := by
    have he : P.height x < 7 * P.scale := by
      have := P.pos
      omega
    exact (Height.distance_bounded hu x he).trans (by
      rw [add_mul, add_comm (d * _)]
      exact Nat.add_le_add_right hx _)
  have hi : U ⊆ P.inner := by
    intro u h
    exact Finset.mem_filter.mpr ⟨hU h,
      (Height.distance_zero _ h).trans_le (Nat.zero_le _)⟩
  have ho : V ⊆ P.outer := by
    intro v h
    exact Finset.mem_filter.mpr ⟨hV h,
      Height.le_distance _ (fun u hu' => hv u hu' v h)⟩
  exact ProductBound.finiteJoint_mono hi ho (Finset.union_subset P.layout.left P.layout.right)
    (h P o hr hbox p)

end UniqueCFT.Record
end
