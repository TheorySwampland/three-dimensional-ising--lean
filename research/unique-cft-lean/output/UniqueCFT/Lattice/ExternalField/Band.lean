module

public import UniqueCFT.Lattice.ExternalField.Chain
public import UniqueCFT.Lattice.ExternalField.LocalField
public import UniqueCFT.Lattice.Mirror.Cover.Surface

/-!
# Locality in lattice bands

Only the real fields on the *open* band affect the cross ratios of
the bounding surfaces. We may also observe any smaller inner block
and any more distant outer block with no loss in the estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open scoped Classical

variable {V : Type*} {J : V → V → ℝ} {S U T : Finset V}

/-- A separator can be used in either direction. -/
theorem Separates.symm (h : Separates J S U T) : Separates J T U S := by
  obtain ⟨X, hS, hT, hc⟩ := h
  refine ⟨Xᶜ, fun i hi hn => hn (hT i hi), hS, ?_⟩
  intro i hi j hj
  rcases hc j (not_not.mp hj) i hi with hu | hu | hz
  · exact Or.inr (Or.inl hu)
  · exact Or.inl hu
  · exact Or.inr (Or.inr hz.symm)

/-- A closed near side whose interior has no edges to its complement
is enough. The near block may meet the separator. -/
theorem Separates.of_cut (A : Finset V) (hS : S ⊆ A) (hT : Disjoint T A)
    (hc : ∀ i ∈ A, i ∉ U → ∀ j ∉ A, J i j = 0 ∧ J j i = 0) :
    Separates J S U T := by
  refine ⟨(A : Set V)ᶜ, fun i hi hn => hn (hS hi), fun i hi => Finset.disjoint_left.mp hT hi, ?_⟩
  intro i hi j hj
  by_cases hu : j ∈ U
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (hc j (not_not.mp hj) hu i hi).symm)

variable [Fintype V] {g : V → ℝ} {C : ℝ}

/-- A new endpoint beyond the first separator is a nonnegative row map. -/
theorem CrossRatioBound.extend_left (h : CrossRatioBound (blockWeight J g U T) C)
    (hsep : Separates J S U T) :
    CrossRatioBound (blockWeight J g S T) C := by
  have he := h.mapLeft (fun u w => blockWeight J g S U u w * (pinnedPart J g U w)⁻¹)
    (fun u w => mul_nonneg (blockWeight_nonneg _ _ _ _ u w) (inv_pos.mpr (pinnedPart_pos _ _ _ w)).le)
  intro u u' v v'
  simpa only [blockWeight_split J g S U T hsep] using he u u' v v'

/-- The same assertion for a new endpoint beyond the last separator. -/
theorem CrossRatioBound.extend_right (h : CrossRatioBound (blockWeight J g S U) C)
    (hsep : Separates J S U T) :
    CrossRatioBound (blockWeight J g S T) C := by
  have he := h.mapRight (fun v w => (pinnedPart J g U w)⁻¹ * blockWeight J g U T w v)
    (fun v w => mul_nonneg (inv_pos.mpr (pinnedPart_pos _ _ _ w)).le (blockWeight_nonneg _ _ _ _ w v))
  intro u u' v v'
  simpa only [blockWeight_split J g S U T hsep, mul_assoc, mul_comm, mul_left_comm] using he u u' v v'

variable {D : Finset Site} {o : Site} {r R : ℕ}

theorem surface_disjoint (D : Finset Site) (o : Site) (hr : r < R) :
    Disjoint (surface D o r) (surface D o R) := by
  apply Finset.disjoint_left.mpr
  exact fun _ hi hj => hr.ne ((mem_surface.mp hi).symm.trans (mem_surface.mp hj))

theorem separates_inside {S T : Finset ↥D} (hS : S ⊆ inside D o r)
    (hT : ∀ i ∈ T, r < latticeRadius (i.val - o)) :
    Separates (coupling (graph D)) S (surface D o r) T :=
  Separates.of_cut _ hS (Finset.disjoint_left.mpr fun i hi hj =>
    (hT i hi).not_ge (mem_inside.mp hj)) (cut_inside D o r)

theorem separates_outside {S T : Finset ↥D} (hT : T ⊆ outside D o R)
    (hS : ∀ i ∈ S, latticeRadius (i.val - o) < R) :
    Separates (coupling (graph D)) T (surface D o R) S :=
  Separates.of_cut _ hT (Finset.disjoint_left.mpr fun i hi hj =>
    (hS i hi).not_ge (mem_outside.mp hj)) (cut_outside D o R)

/-- A transition estimate may use any field coinciding with the actual
one on the open band. In particular both boundary fields may be erased. -/
theorem crossRatioBound_open_band (hr : r < R) (g f : ↥D → ℝ)
    (he : ∀ i : ↥D, r < latticeRadius (i.val - o) → latticeRadius (i.val - o) < R → g i = f i)
    (h : CrossRatioBound (blockWeight (coupling (graph D)) f (surface D o r) (surface D o R)) C) :
    CrossRatioBound (blockWeight (coupling (graph D)) g (surface D o r) (surface D o R)) C :=
  crossRatioBound_of_local_field _ g f _ _ (inside D o r) (outside D o R)
    (separates_inside (Finset.Subset.refl _) (fun _ hi => hr.trans_eq (mem_surface.mp hi).symm))
    (separates_outside (Finset.Subset.refl _) (fun _ hi => (mem_surface.mp hi).trans_lt hr))
    (fun i hi hj => he i (lt_of_not_ge (mt mem_inside.mpr hi)) (lt_of_not_ge (mt mem_outside.mpr hj))) h

/-- All observations in the closed interior and closed exterior inherit
the bound on the two surfaces. -/
theorem crossRatioBound_across_band (hr : r < R) {g : ↥D → ℝ} {S T : Finset ↥D}
    (hS : S ⊆ inside D o r) (hT : T ⊆ outside D o R)
    (h : CrossRatioBound (blockWeight (coupling (graph D)) g (surface D o r) (surface D o R)) C) :
    CrossRatioBound (blockWeight (coupling (graph D)) g S T) C := by
  have ht := h.extend_right
    (separates_outside hT (fun _ hi => (mem_surface.mp hi).trans_lt hr)).symm
  exact ht.extend_left (separates_inside hS (fun i hi => hr.trans_le (mem_outside.mp (hT hi))))

end UniqueCFT.Mixing
end
