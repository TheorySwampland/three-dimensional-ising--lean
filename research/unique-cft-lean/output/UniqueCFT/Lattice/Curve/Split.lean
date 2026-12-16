module

public import UniqueCFT.Entropy.Curve.Conserve
public import UniqueCFT.Lattice.Curve.Seam

/-! Splitting one arm and retaining its first portion. Equality of the
total cost passes to both summands, even if they touch along the cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {B U V X Y A : Set ℂ}

theorem Windows.restrict (h : Windows B U V) (hx : IsOpen X) (hy : IsOpen Y)
    (hi : X ⊆ U) (hj : Y ⊆ V) : Windows B X Y :=
  ⟨h.base,hx,hy,h.base_bound,h.left_bound.subset hi,h.right_bound.subset hj,
    h.base_left.mono_right hi,h.base_right.mono_right hj,h.gap.mono hi hj⟩

theorem Windows.first (h : Windows B V A) (hu : IsOpen U) (hi : U ⊆ A) : Windows B V U :=
  h.restrict h.left hu Subset.rfl hi

theorem Windows.follow (h : Windows B V A) (hu : IsOpen U) (hi : U ⊆ A)
    (hx : IsOpen X) (hj : X ⊆ A) (hd : Disjoint U X) : Windows (B ∪ U) V X :=
  ⟨h.base.union hu,h.left,hx,h.base_bound.union (h.right_bound.subset hi),h.left_bound,
   h.right_bound.subset hj,disjoint_union_left.mpr ⟨h.base_left,h.gap.symm.mono_left hi⟩,
   disjoint_union_left.mpr ⟨h.base_right.mono_right hj,hd⟩,h.gap.mono_right hj⟩

theorem Windows.rest (h : Windows B V A) (hu : IsOpen U) (hi : U ⊆ A) :
    Windows (B ∪ U) V (A \ closure U) :=
  h.follow hu hi (h.right.sdiff isClosed_closure) sdiff_subset
    (disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁))

theorem charge_symm (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (h : Windows B U V) :
    charge Ω M B U V = charge Ω M B V U :=
  (hm.matrix _ h.base h.base_bound).symmetry hΩ (hm.matrix _ h.left h.left_bound)
    (hm.matrix _ h.right h.right_bound) (hm.locality h.base_left)
    (hm.locality h.base_right) (hm.locality h.gap)

theorem Transfers.symm (h : Transfers S N Ω M B U V)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hw : Windows B U V) :
    Transfers S N Ω M B V U :=
  h.converges.congr (.of_forall fun n => reading_symm S (N n) B U V) (charge_symm hΩ hm hw)

theorem join_union (hm : PlanarLocal M) (hc : CircleCover M 1) (hu : IsOpen U)
    (hv : IsOpen V) (hb : Bornology.IsBounded U) (hd : Bornology.IsBounded V) :
    M (U ∪ V) = join (M U) (M V) :=
  hc.glue (c := 0) hm.isotone (hu.union hv) hu hv (hb.union hd)
    subset_union_left subset_union_right sdiff_subset

variable [TopologicalSpace.SeparableSpace H]

theorem charge_chain (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (h : Windows B V A) (hu : IsOpen U) (hi : U ⊆ A) (hx : IsOpen X) (hj : X ⊆ A)
    (hd : Disjoint U X) (he : M A = join (M U) (M X)) :
    charge Ω M B V A = charge Ω M B V U + charge Ω M (B ∪ U) V X := by
  unfold charge
  rw [he,join_union hm hc h.base hu h.base_bound (h.right_bound.subset hi)]
  exact (hm.matrix _ h.base h.base_bound).arm_split hΩ (hm.matrix _ h.left h.left_bound)
    (hm.matrix _ hu (h.right_bound.subset hi)) (hm.matrix _ hx (h.right_bound.subset hj))
    (hm.locality h.base_left) (hm.locality (h.base_right.mono_right hi))
    (hm.locality (h.base_right.mono_right hj)) (hm.locality (h.gap.mono_right hi))
    (hm.locality (h.gap.mono_right hj)) (hm.locality hd)

theorem Transfers.split (h : Transfers S N Ω M B V A) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal M) (hc : CircleCover M 1) (hs : Submodular S) (hN : ∀ n, 0 < N n)
    (hw : Windows B V A) (hu : IsOpen U) (hi : U ⊆ A) (hx : IsOpen X) (hj : X ⊆ A)
    (hd : Disjoint U X) (he : M A = join (M U) (M X)) (ha : A =ᵐ[volume] U ∪ X)
    (h₁ : Lower S N Ω M B V U) (h₂ : Lower S N Ω M (B ∪ U) V X) :
    Transfers S N Ω M B V U ∧ Transfers S N Ω M (B ∪ U) V X := by
  have hw₁ := hw.first hu hi
  have hw₂ := hw.follow hu hi hx hj hd
  apply (h₁.cost hs hN hw₁).split (h₂.cost hs hN hw₂)
  refine h.converges.congr (.of_forall fun n => ?_) (charge_chain hΩ hm hc hw hu hi hx hj hd he)
  dsimp only
  rw [reading_congr S (hN n) hw.base_window hw.left_window hw.right_window hw.base_window
    hw.left_window (hw₁.right_window.union hw₂.right_window) .rfl .rfl ha,
    reading_symm,reading_chain,reading_symm S _ B U,reading_symm S _ (B ∪ U) X]

end UniqueCFT.Entropy.Sweep.Curve
end
