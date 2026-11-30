module

public import NonzeroQFT.AtlasBoxEdge

/-! Oriented bonds and scalar expectations in the finite plus-boundary box. -/

public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators
open MeasureTheory

private def positiveStartBonds (r : ℕ) : Finset BoxBond :=
  box r ×ˢ (Finset.univ : Finset (Fin 3))

private def moveBondStartBack (b : BoxBond) : BoxBond :=
  (b.1 - Pi.single b.2 1, b.2)

private theorem moveBondStartBack_injective : Function.Injective moveBondStartBack := by
  have hleft : Function.LeftInverse (fun b => (boxBondTarget b, b.2)) moveBondStartBack := by
    intro b
    simp [boxBondTarget, moveBondStartBack]
  exact hleft.injective

private def negativeCrossings (r : ℕ) : Finset BoxBond :=
  ((positiveStartBonds r).filter (fun b => (moveBondStartBack b).1 ∉ box r)).image moveBondStartBack

/-- All nearest-neighbor bonds with at least one endpoint in the box, with positive orientation. -/
def plusBoxBonds (r : ℕ) : Finset BoxBond := positiveStartBonds r ∪ negativeCrossings r

private theorem mem_negativeCrossings {r : ℕ} {b : BoxBond} :
    b ∈ negativeCrossings r ↔ b.1 ∉ box r ∧ boxBondTarget b ∈ box r := by
  constructor
  · intro hb
    obtain ⟨⟨x, j⟩, hm, rfl⟩ := Finset.mem_image.mp hb
    simpa [moveBondStartBack, boxBondTarget, positiveStartBonds, and_comm] using
      (Finset.mem_filter.mp hm)
  · rintro ⟨hx, hy⟩
    refine Finset.mem_image.mpr ⟨(boxBondTarget b, b.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, ?_⟩
      simpa only [moveBondStartBack, boxBondTarget, add_sub_cancel_right] using hx
    · simp [moveBondStartBack, boxBondTarget]

theorem mem_plusBoxBonds {r : ℕ} {b : BoxBond} :
    b ∈ plusBoxBonds r ↔ b.1 ∈ box r ∨ boxBondTarget b ∈ box r := by
  simp only [plusBoxBonds, Finset.mem_union, positiveStartBonds, Finset.mem_product,
    Finset.mem_univ, and_true, mem_negativeCrossings]
  tauto

/-- The site-indexed box energy counts each oriented bond touching the box once. -/
theorem boxBond_touching_energy_eq (r : ℕ) (s : Site → ℝ) :
    (∑ x : ↥(box r), s x * ∑ j : Fin 3,
      (s (x.val + Pi.single j 1) +
        (if x.val - Pi.single j 1 ∈ box r then 0 else s (x.val - Pi.single j 1)))) =
      ∑ b ∈ plusBoxBonds r, s b.1 * s (boxBondTarget b) := by
  have hdisjoint : Disjoint (positiveStartBonds r) (negativeCrossings r) := by
    rw [Finset.disjoint_left]
    intro b hb hp
    exact (mem_negativeCrossings.mp hp).1 (Finset.mem_product.mp hb).1
  rw [plusBoxBonds, Finset.sum_union hdisjoint, negativeCrossings,
    Finset.sum_image (fun _ _ _ _ h => moveBondStartBack_injective h), Finset.sum_filter]
  simp only [positiveStartBonds, Finset.sum_product]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property)
    (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) ?_
  intro x _
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [moveBondStartBack, boxBondTarget, sub_add_cancel]
  by_cases hx : x.val - Pi.single j (1 : ℤ) ∈ box r <;> simp [hx, mul_add, mul_comm]

/-- The comparator's plus-boundary exponent sums precisely the oriented bonds touching the box. -/
theorem plus_weight_eq_bonds {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .plus σ = Real.exp (β * ∑ b ∈ plusBoxBonds r,
      localSpin .plus σ b.1 * localSpin .plus σ (boxBondTarget b)) :=
  congrArg (fun y : ℝ => Real.exp (β * y)) (boxBond_touching_energy_eq r (localSpin .plus σ))

theorem box_succ_contains {r : ℕ} {x : Site} (hx : x ∈ box r) (i : Fin 3) :
    x ∈ box (r + 1) ∧ x + Pi.single i 1 ∈ box (r + 1) ∧ x - Pi.single i 1 ∈ box (r + 1) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_add, Nat.cast_one] at hx ⊢
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have hj := hx j
    omega
  all_goals
    by_cases h : j = i
    · subst j
      have hj := hx i
      simp
      omega
    · have hj := hx j
      simp [Pi.single_eq_of_ne h]
      omega

theorem plusBoxBonds_endpoints {r : ℕ} {b : BoxBond} (hb : b ∈ plusBoxBonds r) :
    b.1 ∈ box (r + 1) ∧ boxBondTarget b ∈ box (r + 1) := by
  rcases mem_plusBoxBonds.mp hb with h | h
  · exact ⟨(box_succ_contains h b.2).1, (box_succ_contains h b.2).2.1⟩
  · refine ⟨?_, (box_succ_contains h b.2).1⟩
    simpa only [boxBondTarget, add_sub_cancel_right] using (box_succ_contains h b.2).2.2

/-- The Atlas bonds incident to the cube are the comparator's plus-boundary bonds. -/
theorem atlas_bondFinsetTouch_eq_image (r : ℕ) :
    StatMech.Ising.bondFinsetTouch 3 r = (plusBoxBonds r).image atlasBoxBond := by
  classical
  unfold StatMech.Ising.bondFinsetTouch StatMech.Ising.bondPairsTouch
  rw [atlasBoxFinset_eq]
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_plusBoxBonds,
    StatMech.Lattice.hypercubicLattice_adj, atlas_mem_box_iff]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨_, h, htouch⟩, rfl⟩
    obtain ⟨i, hshift | hshift⟩ := (atlasNearestNeighbour_iff x y).mp h
    · subst y
      exact ⟨(x, i), htouch, rfl⟩
    · subst x
      exact ⟨(y, i), htouch.symm, Sym2.eq_swap⟩
  · rintro ⟨b, htouch, rfl⟩
    exact ⟨(b.1, boxBondTarget b), ⟨plusBoxBonds_endpoints (mem_plusBoxBonds.mpr htouch),
      (atlasNearestNeighbour_iff _ _).mpr ⟨b.2, Or.inl rfl⟩, htouch⟩, rfl⟩

/-- The glued Atlas plus spin matches the comparator spin at interior and exterior sites. -/
theorem atlas_spin_glue_plus_eq_localSpin {r : ℕ} (σ : BoxConfig r) (x : Site) :
    StatMech.Ising.spin (StatMech.Ising.glue (StatMech.Ising.plusField 3)
      (atlasBoxConfigEquiv r σ)) x = localSpin .plus σ x := by
  by_cases hx : x ∈ box r
  · exact atlas_spin_glue_eq_localSpin_of_mem σ .plus _ hx
  · have hx' : x ∉ StatMech.Lattice.box 3 r := fun h => hx ((atlas_mem_box_iff r x).mp h)
    simp [StatMech.Ising.spin, StatMech.Ising.glue_not_mem _ _ hx', StatMech.Ising.plusField,
      localSpin, hx]

/-- The unnormalized plus-boundary Gibbs weights agree on each reindexed configuration. -/
theorem plus_weight_eq_atlas {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .plus σ = StatMech.Ising.fvWeight (StatMech.Ising.plusField 3) r
      (StatMech.Ising.bondFinsetTouch 3 r) β 0 (atlasBoxConfigEquiv r σ) := by
  rw [plus_weight_eq_bonds, StatMech.Ising.fvWeight, StatMech.Ising.fvEnergy,
    zero_mul, sub_zero, mul_neg, neg_mul, neg_neg, atlas_bondFinsetTouch_eq_image,
    Finset.sum_image (fun _ _ _ _ h => atlasBoxBond_injective h)]
  simp only [atlasBoxBond, StatMech.Ising.bond_mk, atlas_spin_glue_plus_eq_localSpin]

/-- The finite-volume magnetization at the origin is the same in both models. -/
theorem boxExpectation_plus_origin_eq_atlas (β : ℝ) (r : ℕ) :
    boxExpectation r β .plus (fun σ => localSpin .plus σ 0) =
      ∫ ω, StatMech.Ising.spin ω (0 : Site)
        ∂(StatMech.Ising.plusMeasure 3 r β 0).toMeasure := by
  change _ = ∫ ω, StatMech.Ising.spin ω (0 : Site)
    ∂StatMech.Ising.fvMeasure (StatMech.Ising.plusField 3) r
      (StatMech.Ising.bondFinsetTouch 3 r) β 0
  exact boxExpectation_eq_atlas_fvMeasure r β .plus _ _ _ _
    (plus_weight_eq_atlas β) (fun σ => (atlas_spin_glue_plus_eq_localSpin σ 0).symm)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
