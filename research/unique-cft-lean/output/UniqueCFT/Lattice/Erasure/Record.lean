module

public import UniqueCFT.Lattice.Erasure.Exit

/-!
# Exposure of all components meeting pinned agreement sites

The record is the set of reached vertices. Summing over its internal
bonds absorbs all signed restrictions. On its complement the remaining
bonds have free colors and the only extra factor is the cost of closing
the exits.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
private theorem sum_disjoint_powerset {X Y : Finset E} (h : Disjoint X Y)
    (F : Finset E → ℝ) :
    (∑ B ∈ (X ∪ Y).powerset, F B) =
      ∑ B ∈ X.powerset, ∑ C ∈ Y.powerset, F (B ∪ C) := by
  have he (B : Finset E) (hb : B ∈ (X ∪ Y).powerset) :
      B ∩ X ∪ B ∩ Y = B := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hb)]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun B => (B ∩ X, B ∩ Y)) (fun p => p.1 ∪ p.2)
    ?_ ?_ he ?_ (fun B hb => congrArg F (he B hb).symm)
  · exact fun _ _ => Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨B,C⟩ hp
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hb)
      (Finset.mem_powerset.mp hc))
  · rintro ⟨B,C⟩ hp
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hp
    have hb' := Finset.mem_powerset.mp hb
    have hc' := Finset.mem_powerset.mp hc
    simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb',
      Finset.inter_eq_left.mpr hc', Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hc'),
      Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left hb'), Finset.union_empty,
      Finset.empty_union]

variable (g : Graph V E) (A : Finset V) (η : V → Bool)

/-- Mass of the indicated component record within the agreement sector S. -/
def recordMass (S R : Finset V) : ℝ :=
  colorTest (doubled g) A η S (fun B => if g.reached B A = R then 1 else 0)

theorem recordMass_nonneg (S R : Finset V) : 0 ≤ recordMass g A η S R := by
  unfold recordMass colorTest
  split
  · refine Finset.sum_nonneg fun B _ => mul_nonneg (fkWiredMass_nonneg _ _ _ _) ?_
    dsimp only
    split <;> norm_num
  · exact le_rfl

theorem recordMass_zero {R : Finset V} (ha : ¬A ⊆ R) (S : Finset V) :
    recordMass g A η S R = 0 := by
  have h (B : Finset E) : g.reached B A ≠ R :=
    fun he => ha (he ▸ g.subset_reached B A)
  simp [recordMass, colorTest, h]

private theorem record_as_sum {S : Finset V} (ha : A ⊆ S) (R : Finset V) :
    recordMass g A η S R =
      ∑ B ∈ (g.edges S).powerset, if g.reached B A = R then
        fkWiredMass (doubled g) S (colors A η) B else 0 := by
  simp only [recordMass, colorTest, ha, ↓reduceIte, mul_ite, mul_one, mul_zero]
  rfl

theorem recordMass_split {R U : Finset V} (hd : Disjoint R U) :
    recordMass g A η (R ∪ U) R =
      recordMass g A η R R * (Real.exp (-2 * ∑ v ∈ U, exitStrength g R v) *
        (doubled g).Z U 0) := by
  by_cases ha : A ⊆ R
  · have he : (R ∪ U) \ R = U := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have hn : v ∈ U → v ∉ R := fun h => Finset.disjoint_right.mp hd h
      tauto
    have hs : g.edges R ∪ g.edges U ⊆ g.edges (R ∪ U) :=
      Finset.union_subset (g.edges_mono Finset.subset_union_left)
        (g.edges_mono Finset.subset_union_right)
    let L (S : Finset V) (B : Finset E) :=
      if g.reached B A = R then fkWiredMass (doubled g) S (colors A η) B else 0
    have hsum : (∑ B ∈ (g.edges R ∪ g.edges U).powerset, L (R ∪ U) B) =
        recordMass g A η (R ∪ U) R := by
      rw [record_as_sum g A η (ha.trans Finset.subset_union_left)]
      refine Finset.sum_subset (Finset.powerset_mono.mpr hs) ?_
      intro B hb hn
      have hne : g.reached B A ≠ R := by
        intro h
        have hc := ((g.reached_eq_iff_split ha (Finset.mem_powerset.mp hb)).mp h).1
        rw [he] at hc
        exact hn (Finset.mem_powerset.mpr hc)
      exact ite_eq_right hne
    rw [← hsum, sum_disjoint_powerset (g.edges_disjoint hd), record_as_sum g A η ha,
      ← fkMass_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B hb => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hc => ?_
    have hb' := Finset.mem_powerset.mp hb
    have hc' : C ⊆ g.edges U := Finset.mem_powerset.mp hc
    have he' : g.reached (B ∪ C) A = g.reached B A := by
      rw [g.reached_inter_edges ha hd (Finset.union_subset_union hb' hc'),
        Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb',
        Finset.disjoint_iff_inter_eq_empty.mp ((g.edges_disjoint hd).symm.mono_left hc'),
        Finset.union_empty]
    unfold L
    rw [he', colorMass_split g hd ha hb' hc']
    split <;> ring
  · rw [recordMass_zero g A η ha, recordMass_zero g A η ha, zero_mul]

/-- The exact finite disintegration by the reached set. -/
theorem colorTest_record (S : Finset V) (F : Finset V → ℝ) :
    colorTest (doubled g) A η S (fun B => F (g.reached B A)) =
      ∑ R ∈ S.powerset, recordMass g A η S R * F R := by
  by_cases ha : A ⊆ S
  · simp only [recordMass, colorTest, ha, ↓reduceIte, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hb => ?_
    have hr := Finset.mem_powerset.mpr (g.reached_subset
      (show B ⊆ g.edges S from Finset.mem_powerset.mp hb) ha)
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      hr, ↓reduceIte]
  · simp [recordMass, colorTest, ha]

end UniqueCFT.Erasure

end
