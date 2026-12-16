module

public import UniqueCFT.Entropy.Contact.Basis
public import UniqueCFT.Entropy.Planar.Diagonal.Hull

/-! Local exhaustion by disks inside compact subwindows gives internal
approximants to every operator of the limiting algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra Filter Metric Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {r : ℝ} {A : Set ℂ} {U : ℕ → Set ℂ}

theorem OpenExhaustion.le_limitHull (h : OpenExhaustion A U) (hm : Monotone M)
    (hs : CircleCover M r) (ha : IsOpen A) (hb : Bornology.IsBounded A) :
    M A ≤ limitHull (fun n => M (U n)) := by
  apply hs A ha hb 0
  intro z hz
  obtain ⟨d,hd,he⟩ := h.cover z hz.1
  obtain ⟨i,hi⟩ := he.exists
  exact ⟨d,hd,hi.trans (h.subset i),limitHull.eventual (he.mono fun _ hv => hm hv)⟩

theorem OpenExhaustion.inner (h : OpenExhaustion A U) (hm : Monotone M)
    (hs : CircleCover M r) (ha : IsOpen A) (hb : Bornology.IsBounded A) (Ω : H) :
    Inner Ω (fun n => M (U n)) (M A) :=
  limitHull.inner (h.le_limitHull hm hs ha hb) (fun i => hm (h.subset i)) Ω

theorem OpenExhaustion.matrices [TopologicalSpace.SeparableSpace H]
    (h : OpenExhaustion A U) (hm : PlanarLocal M)
    (hs : CircleCover M r) (ha : IsOpen A) (hb : Bornology.IsBounded A) :
    ∃ S, (∀ n, S n ≤ M (U n)) ∧ Matrices atTop S (M A) :=
  exists_matrices_of_limitHull (S := fun i => M (U i))
    (fun i => hm.matrix _ (h.open_set i) (hb.subset (h.subset i)))
    (fun i => hm.isotone (h.subset i)) (h.le_limitHull hm.isotone hs ha hb)

end UniqueCFT.Entropy.Sweep
end
