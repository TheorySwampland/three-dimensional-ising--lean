module

public import StressTensor.Shear.Matrix.Pair

/-! Independence under arbitrary disjoint changes of the spherical cuts.
A common refinement shrinks each finite sphere and enlarges the outer one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y u : Space μ} {S : Finset (Point 2)} {b c : Cut}

def Cut.refine (b c : Cut) : Cut where
  width z := min (b.width z) (c.width z)
  limit := max b.limit c.limit

theorem Fits.refine (hb : Fits S b) (hc : Fits S c) : Fits S (b.refine c) := by
  refine ⟨fun z hz => lt_min (hb.positive z hz) (hc.positive z hz),
    hb.limit.trans_le (le_max_left _ _),?_,?_⟩
  · intro z hz
    exact (add_le_add le_rfl (min_le_left _ _)).trans ((hb.outer z hz).trans (le_max_left _ _))
  intro z hz w hw h
  exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (hb.apart z hz w hw h)

def testRegion (S : Finset (Point 2)) (b : Cut) : Option S → Set (Point 2)
  | none => inside b.limit
  | some z => outsideAt z.val (b.width z.val)

theorem slot_local (hs : IsScaleCovariant μ Δ) (x y u : Space μ) (hb : Fits S b)
    (hc : Fits S c) (hn : ∀ z, c.width z ≤ b.width z) (hf : b.limit ≤ c.limit)
    (i j : Option S) (h : i ≠ j) :
    slot hμ hs x y u S c j ∈ localSpace μ (testRegion S b i) := by
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some z =>
      have he : insideAt z.val (c.width z.val) ⊆ inside b.limit := by
        rw [← insideAt_zero]
        apply insideAt_subset
        rw [sub_zero,add_comm]
        exact (add_le_add le_rfl (hn z.val)).trans (hb.outer z.val z.property)
      exact localSpace_mono μ he
        (insertion_inside hμ hs x u z.val (hc.positive z.val z.property))
  | some z =>
    cases j with
    | none =>
      have he : outside c.limit ⊆ outsideAt z.val (b.width z.val) := by
        rw [← outsideAt_zero]
        apply outsideAt_subset
        rw [sub_zero,add_comm]
        exact (hb.outer z.val z.property).trans hf
      exact localSpace_mono μ he (outer_outside hs y hc.limit)
    | some w =>
      have hzw : z.val ≠ w.val := fun he => h (congrArg some (Subtype.ext he))
      have he := (add_le_add le_rfl (hn w.val)).trans
        (hb.apart z.val z.property w.val w.property hzw)
      exact localSpace_mono μ (separated_ball he)
        (insertion_inside hμ hs x u w.val (hc.positive w.val w.property))

theorem slot_bounded (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    (S : Finset (Point 2)) (b : Cut) (i : Option S) :
    Bounded (slot hμ hcf.1 x y u S b i) := by
  cases i with
  | none => exact outer_bounded hμ hcf.1 hy _
  | some z => exact insertion_bounded hμ hcf.1 hx hu _ _

theorem moment_refine (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    (hb : Fits S b) (hc : Fits S c) (hn : ∀ z, c.width z ≤ b.width z)
    (hf : b.limit ≤ c.limit) :
    moment hμ hcf.1 x y u S b = moment hμ hcf.1 x y u S c := by
  refine integralProduct_exchange (U := testRegion S b)
    (slot_bounded hμ hcf hx hy hu S b) (slot_bounded hμ hcf hx hy hu S c)
    (slot_local hμ hcf.1 x y u hb hb (fun _ => le_rfl) le_rfl)
    (slot_local hμ hcf.1 x y u hb hc hn hf) ?_
  intro i F hF
  cases i with
  | none => exact outer_pair hμ hcf hy hb.limit hf hF
  | some z => exact (insertion_pair hμ hcf hx hu (hc.positive z.val z.property) (hn z.val) hF).symm

theorem moment_eq (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    (hb : Fits S b) (hc : Fits S c) :
    moment hμ hcf.1 x y u S b = moment hμ hcf.1 x y u S c := by
  have hd := hb.refine hc
  exact (moment_refine hμ hcf hx hy hu hb hd (fun _ => min_le_left _ _) (le_max_left _ _)).trans
    (moment_refine hμ hcf hx hy hu hc hd (fun _ => min_le_right _ _) (le_max_right _ _)).symm

theorem value_eq (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    (hb : Fits S b) :
    value hμ hcf.1 x y u S = moment hμ hcf.1 x y u S b := by
  have hh : ∃ c, Fits S c := ⟨b,hb⟩
  rw [value,dite_eq_left hh]
  exact moment_eq hμ hcf hx hy hu hh.choose_spec hb

end StressTensor.Shear.Element
end
