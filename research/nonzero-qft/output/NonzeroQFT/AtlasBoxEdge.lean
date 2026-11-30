module

public import NonzeroQFT.AtlasBoxCore
public import NonzeroQFT.GriffithsBox

/-! The unordered internal bonds in Atlas are the positively oriented bonds of the comparator.
Atlas source: Deicyde/atlas-lean at commit 035e1808ca0c8983682b74153a02628d616d77ce,
MathlibExt/Combinatorics/SimpleGraph/Lattice/HypercubicLattice.lean and
PhyslibExt/CondensedMatter/IsingModel/InfiniteVolume.lean. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The unordered pair of endpoints of a positively directed comparator bond. -/
def atlasBoxBond (b : BoxBond) : Sym2 Site := s(b.1, boxBondTarget b)

/-- Forgetting the chosen orientation of a positive lattice bond is injective. -/
theorem atlasBoxBond_injective : Function.Injective atlasBoxBond := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨rfl, heq⟩ | ⟨hxy, hyx⟩
  · change x + Pi.single i (1 : ℤ) = x + Pi.single j 1 at heq
    have hdir := congrFun (add_left_cancel heq) i
    have hij : i = j := by
      by_contra hn
      simp [hn] at hdir
    exact congrArg (x, ·) hij
  · have hxi : x i = y i + (Pi.single j (1 : ℤ) : Site) i := congrFun hxy i
    have hyi : x i + 1 = y i := by simpa [boxBondTarget] using congrFun hyx i
    by_cases hij : i = j
    · subst j
      simp at hxi
      omega
    · simp [Pi.single_eq_of_ne hij] at hxi
      omega

/-- Atlas' integer `ℓ¹` distance is one exactly for unoriented comparator bonds. -/
theorem atlasNearestNeighbour_iff (x y : Site) :
    (∑ i, (x i - y i).natAbs) = 1 ↔
      ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1 := by
  constructor
  · intro h
    let distance (i : Fin 3) := (x i - y i).natAbs
    change (∑ i, distance i) = 1 at h
    have hp : 0 < ∑ i, distance i := by simp [h]
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => Nat.zero_le (distance j))).mp hp
    have hd := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) distance (Finset.mem_univ i)
    have hdi : distance i = 1 := by omega
    have hz : ∑ j ∈ Finset.univ.erase i, distance j = 0 := by omega
    have heq (j : Fin 3) (hj : j ≠ i) : x j = y j := by
      have hzero : (x j - y j).natAbs = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (distance k))).mp hz j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      omega
    have hunit : (x i - y i).natAbs = 1 := hdi
    have hs : y i = x i + 1 ∨ x i = y i + 1 := by omega
    rcases hs with hplus | hplus
    · refine ⟨i, Or.inl ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa using hplus
      · simpa [Pi.single_eq_of_ne hj] using (heq j hj).symm
    · refine ⟨i, Or.inr ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa using hplus
      · simpa [Pi.single_eq_of_ne hj] using heq j hj
  · rintro ⟨i, rfl | rfl⟩
    · rw [Fintype.sum_eq_single i]
      · simp
      · intro j hj
        simp [Pi.single_eq_of_ne hj]
    · rw [Fintype.sum_eq_single i]
      · simp
      · intro j hj
        simp [Pi.single_eq_of_ne hj]

/-- Adjacency in the Atlas graph admits either orientation of a comparator bond. -/
theorem atlas_hypercubic_adj_iff_target (x y : Site) :
    (StatMech.Lattice.hypercubicLattice 3).Adj x y ↔
      ∃ i, y = boxBondTarget (x, i) ∨ x = boxBondTarget (y, i) :=
  atlasNearestNeighbour_iff x y

/-- The image of the Atlas ordered nearest-neighbour pairs in the cube contains precisely
the unordered pairs determined by comparator bonds. -/
private theorem atlas_internalPairs_eq_image (r : ℕ) :
    ((((box r) ×ˢ (box r)).filter (fun p =>
      (∑ i, (p.1 i - p.2 i).natAbs) = 1)).image (fun p => s(p.1, p.2))) =
      (boxBonds r).image atlasBoxBond := by
  classical
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_boxBonds]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, h⟩, rfl⟩
    obtain ⟨i, hshift | hshift⟩ := (atlasNearestNeighbour_iff x y).mp h
    · subst y
      exact ⟨(x, i), ⟨hx, hy⟩, rfl⟩
    · subst x
      exact ⟨(y, i), ⟨hy, hx⟩, Sym2.eq_swap⟩
  · rintro ⟨⟨x, i⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(x, x + Pi.single i 1), ⟨⟨hx, hy⟩,
      (atlasNearestNeighbour_iff _ _).mpr ⟨i, Or.inl rfl⟩⟩, rfl⟩

/-- The internal edges of the Atlas cube are precisely the images of the comparator bonds. -/
theorem atlas_bondFinsetInternal_eq_image (r : ℕ) :
    StatMech.Ising.bondFinsetInternal 3 r = (boxBonds r).image atlasBoxBond := by
  unfold StatMech.Ising.bondFinsetInternal StatMech.Ising.bondPairsInternal
  rw [atlasBoxFinset_eq]
  exact atlas_internalPairs_eq_image r

/-- Positive orientation labels the internal Atlas edges bijectively. -/
def atlasInternalEdgeEquiv (r : ℕ) :
    (boxBonds r : Type) ≃ (StatMech.Ising.bondFinsetInternal 3 r : Type) := by
  let edge (b : boxBonds r) : StatMech.Ising.bondFinsetInternal 3 r :=
    ⟨atlasBoxBond b, (atlas_bondFinsetInternal_eq_image r) ▸ Finset.mem_image_of_mem _ b.property⟩
  refine Equiv.ofBijective edge ⟨fun _ _ h => Subtype.ext (atlasBoxBond_injective
    (congrArg Subtype.val h)), ?_⟩
  intro e
  have he : e.val ∈ (boxBonds r).image atlasBoxBond :=
    (atlas_bondFinsetInternal_eq_image r) ▸ e.property
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp he
  exact ⟨⟨b, hb⟩, Subtype.ext he⟩

/-- Every summand of the Atlas internal energy occurs once in the comparator bond sum. -/
theorem atlas_sum_bondFinsetInternal {M : Type*} [AddCommMonoid M] (r : ℕ) (F : Sym2 Site → M) :
    ∑ e ∈ StatMech.Ising.bondFinsetInternal 3 r, F e =
      ∑ b ∈ boxBonds r, F (atlasBoxBond b) := by
  rw [atlas_bondFinsetInternal_eq_image]
  exact Finset.sum_image (fun _ _ _ _ h => atlasBoxBond_injective h)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
