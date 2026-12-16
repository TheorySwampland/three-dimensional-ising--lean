module

public import UniqueCFT.Lattice.Mixing.GermPin
public import UniqueCFT.Lattice.Transfer.Box
public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.Record.Reflection
public import UniqueCFT.Lattice.ExternalField.Separated

/-!
# Conditional lower comparison at the critical time plane

An upper reading can approach the plane itself. The separation hypothesis
only concerns the unobserved plane sites, while the lower reading may
look at the entire opposite half of the box.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Entropy Record
open UniqueCFT.Transfer (bulkRead eventProb)

variable {S A T : Finset Site} {n : ℕ}

/-- The part of a fixed set of sites present in the current free box. -/
def boxFragment (n : ℕ) (S : Finset Site) : Finset ↥(box n) :=
  Finset.univ.filter fun i => i.val ∈ S

@[simp] lemma mem_boxFragment {x : ↥(box n)} : x ∈ boxFragment n S ↔ x.val ∈ S := by
  simp [boxFragment]

lemma box_preimage_local (n : ℕ) (s : Pattern S) :
    EventLocal (boxFragment n S) (bulkRead ⁻¹' cylinder s) := by
  intro σ τ he
  apply UniqueCFT.Transfer.cylinder_local s
  intro x hx
  by_cases hi : x ∈ QFTModel.Ising3D.box n
  · exact (UniqueCFT.Transfer.bulkRead_of_mem σ hi).trans
      ((he ⟨x, hi⟩ (mem_boxFragment.mpr hx)).trans (UniqueCFT.Transfer.bulkRead_of_mem τ hi).symm)
  · simp [bulkRead, hi]

lemma box_preimage_pattern (ha : A ⊆ box n) (a : Pattern A) :
    ∃ w : Pattern (boxFragment n A), bulkRead ⁻¹' cylinder a = patternEvent (boxFragment n A) w := by
  let w : Pattern (boxFragment n A) := fun i => a ⟨i.val.val, mem_boxFragment.mp i.property⟩
  refine ⟨w, ?_⟩
  ext σ
  change (readPattern A (bulkRead σ) = a) ↔ (fun i : ↥(boxFragment n A) => σ i.val) = w
  constructor
  · intro h
    funext i
    have he := congrFun h ⟨i.val.val, mem_boxFragment.mp i.property⟩
    exact (UniqueCFT.Transfer.bulkRead_of_mem σ i.val.property).symm.trans he
  · intro h
    funext i
    rw [readPattern, UniqueCFT.Transfer.bulkRead_of_mem _ (ha i.property)]
    exact congrFun h ⟨⟨i.val, ha i.property⟩, mem_boxFragment.mpr i.property⟩

lemma box_event_eq (n : ℕ) (E : Set SpinConfiguration) :
    eventProb n E = spinProb (boxJ n) 0 (bulkRead ⁻¹' E) := by
  refine (UniqueCFT.Transfer.eventProb_eq n E).trans ?_
  refine (average_eq_boxExpectation n (fun σ => E.indicator 1 (bulkRead σ))).symm.trans ?_
  apply congrArg (DSS.average (boxJ n) 0)
  funext σ
  rw [Set.indicator_apply, Pi.one_apply]
  exact if_congr Iff.rfl rfl rfl

private def lowerClosed (n : ℕ) : Finset ↥(box n) := (upper n)ᶜ

private lemma mem_lowerClosed {x : ↥(box n)} : x ∈ lowerClosed n ↔ x.val 0 ≤ 0 := by
  simp [lowerClosed, upper, foldedBox_mem_side]

private lemma plane_cut {n : ℕ} : ∀ x ∈ lowerClosed n, x ∉ plane n →
    ∀ y, y ∉ lowerClosed n → boxJ n x y = 0 ∧ boxJ n y x = 0 := by
  intro x hx hp y hy
  exact (upper_cut y (not_not.mp (mt Finset.mem_compl.mpr hy)) x
    (Finset.mem_compl.mp hx) hp).symm

theorem box_germ_lower (hs : ∀ x ∈ S, 0 ≤ x 0) (ha : ∀ x ∈ A, x 0 = 0)
    (ht : ∀ x ∈ T, x 0 ≤ 0) (ha' : A ⊆ box n) {C : ℝ}
    (h : ∀ g, CrossRatioBound
      (blockWeight (boxJ n) g (boxFragment n S) (plane n \ boxFragment n A)) C)
    (s : Pattern S) (a : Pattern A) (t : Pattern T) :
    eventProb n (cylinder s ∩ cylinder a) * eventProb n (cylinder t ∩ cylinder a) ≤
      C * eventProb n ((cylinder s ∩ cylinder t) ∩ cylinder a) * eventProb n (cylinder a) := by
  have hAP : boxFragment n A ⊆ plane n :=
    fun _ hx => foldedBox_mem_plane.mpr (ha _ (mem_boxFragment.mp hx))
  have hPD : plane n ⊆ lowerClosed n :=
    fun _ hx => mem_lowerClosed.mpr (foldedBox_mem_plane.mp hx).le
  have hS : ∀ x ∈ boxFragment n S, x ∉ lowerClosed n ∨ x ∈ plane n := by
    intro x hx
    rcases (hs _ (mem_boxFragment.mp hx)).eq_or_lt with he | he
    · exact Or.inr (foldedBox_mem_plane.mpr he.symm)
    · exact Or.inl (mt mem_lowerClosed.mp he.not_ge)
  have ht' : EventLocal (lowerClosed n) (bulkRead ⁻¹' cylinder t) :=
    fun σ τ hστ => box_preimage_local n t σ τ fun _ hx =>
      hστ _ (mem_lowerClosed.mpr (ht _ (mem_boxFragment.mp hx)))
  obtain ⟨w, hw⟩ := box_preimage_pattern ha' a
  have hresult := spinProb_across _ w (boxJ n) hAP hPD plane_cut hS (box_preimage_local n s) ht' h
  rw [← hw] at hresult
  simp only [box_event_eq]
  exact hresult

/-- A single constant for every near-plane record, independent of how
close to the plane the upper and lower readings lie. -/
theorem exists_germ_lower (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧ ∀ (o : Site) (R : ℕ), b ≤ R →
      ∀ S A T : Finset Site, (∀ x ∈ S, 0 ≤ x 0) → (∀ x ∈ A, x 0 = 0) →
      (∀ x ∈ T, x 0 ≤ 0) → (∀ x ∈ S, latticeRadius (x - o) ≤ k * R) →
      (∀ x ∈ S, ∀ y : Site, y 0 = 0 → y ∉ A → R ≤ latticeRadius (y - x)) →
      ∀ (s : Pattern S) (a : Pattern A) (t : Pattern T),
        Entropy.Transfer.pair ν.val S A s a * Entropy.Transfer.pair ν.val T A t a ≤
          C * Entropy.Transfer.triple ν.val s a t * ν.val.toMeasure.real (cylinder a) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro o R hR S A T hs ha ht hnear hfar s a t
  apply le_of_tendsto_of_tendsto
    ((UniqueCFT.Transfer.tendsto_pair ν s a).mul (UniqueCFT.Transfer.tendsto_pair ν t a))
    (((UniqueCFT.Transfer.tendsto_triple ν s a t).const_mul C).mul
      (UniqueCFT.Transfer.tendsto_eventProb ν (UniqueCFT.Transfer.cylinder_local a)
        (measurableSet_cylinder a)))
  filter_upwards [eventually_subset_box A] with n hn
  apply box_germ_lower hs ha ht hn _ s a t
  exact h (box n) o R hR _ _ (fun _ hx => hnear _ (mem_boxFragment.mp hx))
    (fun _ hx y hy => hfar _ (mem_boxFragment.mp hx) y.val
      (foldedBox_mem_plane.mp (Finset.mem_sdiff.mp hy).1)
      (mt mem_boxFragment.mpr (Finset.mem_sdiff.mp hy).2))

end UniqueCFT.Mixing

end
