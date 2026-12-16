module

public import UniqueCFT.Entropy.Contact.Seam
public import UniqueCFT.Entropy.Planar.Diagonal.Approx

/-! Recover the full conditional information from ordinary open probes.
No finite-dimensional approximant to the whole arm needs to lie in any
particular compact window. The probes only need to exhaust the arm
locally. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter Set Metric
open scoped ENNReal Topology

namespace PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {S X Y : ℕ → VonNeumannAlgebra H}
    {D A B : VonNeumannAlgebra H} {K : ℝ≥0∞}

/-- Increasing the second reading from the inside can be done for each
fixed finite factor of the test algebra separately. -/
theorem Inner.charge_le (h : Inner Ω S B) (hΩ : ‖Ω‖ = 1) (ha : Apart B A)
    (he : ∀ n, chargeAt Ω D (S n) A ≤ K) : chargeAt Ω D B A ≤ K := by
  apply chargeAt_le
  intro T ht hT
  apply le_of_tendsto (ENNReal.tendsto_ofReal
    ((h.mutual_tendsto hΩ ht (ha.symm.mono hT le_rfl)).sub_const (mutualInfo Ω T D)))
  exact Eventually.of_forall fun n => (change_le ht hT _ _ _).trans (he n)

/-- Exhaust one arm with a fixed test on the other. Symmetry then lets
us exhaust the testing arm by the very same argument. -/
theorem charge_le_of_exhaustion (hΩ : ‖Ω‖ = 1) (hd : Approximable D)
    (hb : Approximable B) (hx : ∀ i, Approximable (X i)) (hy : ∀ i, Approximable (Y i))
    (hxa : ∀ i, X i ≤ A) (hyb : ∀ i, Y i ≤ B)
    (hi : Inner Ω (fun i => join D (X i)) (join D A))
    (hj : Inner Ω (fun i => join D (Y i)) (join D B))
    (hda : Apart D A) (ha : Apart (join D A) B)
    (he : ∀ i j, chargeAt Ω D (join D (X i)) (Y j) ≤ K) :
    chargeAt Ω D (join D A) B ≤ K := by
  have hdb := ha.mono (le_join_left _ _) le_rfl
  have hab := ha.mono (le_join_right _ _) le_rfl
  apply hi.charge_le hΩ ha
  intro i
  have hdx := hda.mono le_rfl (hxa i)
  have hxb := hab.mono (hxa i) le_rfl
  rw [hd.symmetry hΩ (hx i) hb hdx hdb hxb]
  apply hj.charge_le hΩ (hdx.join_left hxb.symm)
  intro j
  rw [hd.symmetry hΩ (hy j) (hx i) (hdb.mono le_rfl (hyb j)) hdx
    (hxb.symm.mono (hyb j) le_rfl)]
  exact he i j

end PulseWord.Algebra

namespace Sweep
open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {r : ℝ}
    {A : Set ℂ} {U : ℕ → Set ℂ}

/-- An interior exhaustion, without any nesting requirement. -/
structure OpenExhaustion (A : Set ℂ) (U : ℕ → Set ℂ) : Prop where
  open_set : ∀ n, IsOpen (U n)
  inside : ∀ n, closure (U n) ⊆ A
  cover : ∀ z ∈ A, ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ball z d ⊆ U n

theorem OpenExhaustion.subset (h : OpenExhaustion A U) (n : ℕ) : U n ⊆ A :=
  subset_closure.trans (h.inside n)

theorem OpenExhaustion.adjoin (h : OpenExhaustion A U) (hm : Monotone M)
    (hs : CircleCover M r) (ha : IsOpen A) (hb : Bornology.IsBounded A)
    (Ω : H) (D : VonNeumannAlgebra H) :
    Inner Ω (fun i => join D (M (U i))) (join D (M A)) := by
  apply limitHull.inner _ (fun i => join_mono le_rfl (hm (h.subset i)))
  apply join_le.mpr
  refine ⟨limitHull.eventual (Eventually.of_forall fun _ => le_join_left _ _),?_⟩
  apply hs A ha hb 0
  intro z hz
  obtain ⟨d,hd,he⟩ := h.cover z hz.1
  obtain ⟨i,hi⟩ := he.exists
  exact ⟨d,hd,hi.trans (h.subset i),limitHull.eventual
    (he.mono fun _ hv => (hm hv).trans (le_join_right _ _))⟩

end Sweep
end UniqueCFT.Entropy
end
