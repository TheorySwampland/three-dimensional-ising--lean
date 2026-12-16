module

public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Entropy.Contact.Transfer
public import UniqueCFT.Entropy.Contact.Interior
public import UniqueCFT.Entropy.Isolated.Extension

/-! Two separated windows in a common placement. Weak localization
may enlarge both windows. The full conditional quantity will use this
allowance only at its smaller inclusion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Planar Set Filter Geometry
open scoped ENNReal Topology

def pairMean (S : Finset Site → ℝ) (N : ℝ) (U V : Set ℂ) : ℝ :=
  Geometry.mutualInfo (planeReading S) (magnify N U) (magnify N V)

variable {S : Finset Site → ℝ} {B U V X Y : Set ℂ}

theorem reading_pair (S : Finset Site → ℝ) (N : ℝ) (B U V : Set ℂ) :
    reading S N B U V = pairMean S N V (B ∪ U) - pairMean S N V B := by
  simp only [reading,conditional,pairMean,Geometry.mutualInfo,magnify,image_union]
  rw [union_comm ((fun z => N • z) '' V) ((fun z => N • z) '' B),
    union_comm ((fun z => N • z) '' V) (((fun z => N • z) '' B) ∪ ((fun z => N • z) '' U))]
  ring

theorem reading_mono (h : Submodular S) {N : ℝ} (hN : 0 < N)
    (hb : Window B) (hu : Window U) (hv : Window V) (hx : Window X) (hy : Window Y)
    (hd : Disjoint X Y) (hi : U ⊆ X) (hj : V ⊆ Y) :
    reading S N B U V ≤ reading S N B X Y := by
  obtain ⟨hf,hu'⟩ := sample_eq S hN hb hu hv
  obtain ⟨hg,hx'⟩ := sample_eq S hN hb hx hy
  rw [← hu',← hx']
  exact MeasureTheory.integral_mono hf hg (sample_mono h hN hx hy hd hi hj B)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ}

structure PairTransfer (S : Finset Site → ℝ) (N : ℕ → ℝ) (Ω : H)
    (M : Set ℂ → VonNeumannAlgebra H) : Prop where
  finite : ∀ ⦃U V : Set ℂ⦄, IsOpen U → Bornology.IsBounded U → IsOpen V →
    Bornology.IsBounded V → Disjoint (closure U) (closure V) → FiniteInfo Ω (M U) (M V)
  lower : ∀ ⦃U V : Set ℂ⦄, IsOpen U → Bornology.IsBounded U → IsOpen V →
    Bornology.IsBounded V → Disjoint (closure U) (closure V) →
    ∀ y < PulseWord.Algebra.mutualInfo Ω (M U) (M V),
      ∀ᶠ n in atTop, y < pairMean S (N n) U V
  upper : ∀ ⦃U V X Y : Set ℂ⦄, Window U → Window V →
    IsOpen X → Bornology.IsBounded X → IsOpen Y → Bornology.IsBounded Y →
    closure U ⊆ X → closure V ⊆ Y → Disjoint (closure X) (closure Y) →
    ∀ y > PulseWord.Algebra.mutualInfo Ω (M X) (M Y),
      ∀ᶠ n in atTop, pairMean S (N n) U V < y

theorem PairTransfer.transport {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Ω' : K} {M' : Set ℂ → VonNeumannAlgebra K}
    (h : PairTransfer S N Ω M) (e : H ≃ₗᵢ[ℂ] K) (hΩ : ‖Ω‖ = 1) (he : e Ω = Ω')
    (hm : ∀ A, IsOpen A → M' A = represent e (M A)) :
    PairTransfer S N Ω' M' := by
  subst Ω'
  constructor
  · intro A B ha ha' hb hb' hd
    rw [hm _ ha,hm _ hb,finiteInfo_represent _ hΩ]
    exact h.finite ha ha' hb hb' hd
  · intro A B ha ha' hb hb' hd y hy
    rw [hm _ ha,hm _ hb,mutualInfo_represent _ hΩ] at hy
    exact h.lower ha ha' hb hb' hd y hy
  intro A B C D ha hb hc hc' hd hd' hi hj he y hy
  rw [hm _ hc,hm _ hd,mutualInfo_represent _ hΩ] at hy
  exact h.upper ha hb hc hc' hd hd' hi hj he y hy

end UniqueCFT.Entropy.Sweep.Curve
end
