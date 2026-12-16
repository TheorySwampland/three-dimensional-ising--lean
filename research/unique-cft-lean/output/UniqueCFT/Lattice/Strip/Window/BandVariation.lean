module

public import UniqueCFT.Lattice.Strip.Window.VariationLimit
public import UniqueCFT.Lattice.Narrow.Event
public import UniqueCFT.Lattice.PlanePinBridge
public import UniqueCFT.Lattice.PlaneSupport

/-! A variation estimate in the infinite critical plane law under
arbitrary additional plane pins. The box estimate is uniform in the
values of the pins and both sizes of the alphabets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Transfer Record Narrow QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

namespace Likelihood

variable {n : ℕ} {E S B : Finset PlaneSite} (he : E ⊆ planeBox n) (e : Pattern E)

theorem pair_box (x : Pattern B) (y : Pattern S) :
    pair (planePinnedLaw he e) B S x y = boxProb he e (planeEvent n x ∩ planeEvent n y) := by
  let z : Pattern (∅ : Finset PlaneSite) := fun _ => false
  have hz : planeEvent n z = Set.univ := by simp [planeEvent, z]
  have h := boxProb_endpoints he e x y z
  rw [hz, Set.inter_univ, planePinnedTable_eq, Entropy.cylinder_empty, Set.inter_univ] at h
  exact h.symm

theorem weight_box (x : Pattern B) :
    Entropy.weight (planePinnedLaw he e) x = boxProb he e (planeEvent n x) := by
  let z : Pattern (∅ : Finset PlaneSite) := fun _ => false
  have hz : planeEvent n z = Set.univ := by simp [planeEvent, z]
  have h := pair_box he e x z
  rw [hz, Set.inter_univ, pair, Entropy.cylinder_empty, Set.inter_univ] at h
  exact h

theorem variation_box (hb : B ⊆ planeBox n) (hs : S ⊆ planeBox n) {δ : ℝ}
    (h : EventVariation (boxJ n) 0 (planeBlock he) (planeBlockPattern he e)
      (planeBlock hb) (planeBlock hs) δ) :
    variation (PinnedLaw (planeBoxLaw n) e) B S ≤ δ := by
  rw [← planePinnedLaw_eq he e]
  simp only [variation, pair_box, weight_box, boxProb_pinned]
  exact h (readPlane n B) (readPlane n S) (readPlane_local hb) (readPlane_local hs)

variable {a δ D u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ}

theorem band_variation (ν : CriticalState) (q : Power)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hD : 0 < D) (hsmall : 3 * (q.b : ℝ) * (δ + a) ≤ D)
    (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ht : ∀ i ∈ B, InTube γ u v δ (a • Sweep.position ω i))
    (hf : ∀ i ∈ B, ∀ j ∈ S, D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) :
    variation (PinnedLaw (planeLaw ν) e) B S ≤
      q.cost (eVariationOn γ (Set.Icc u v)).toReal D * (δ + a) ^ (q.α - 1 / 2) := by
  apply variation_le_of_boxes (planeBoxLaw_converges ν) (planeLaw_weight_pos ν e).ne'
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop E),
    tendsto_planeBox.eventually (eventually_ge_atTop B),
    tendsto_planeBox.eventually (eventually_ge_atTop S)] with m he hb hs
  refine variation_box he e hb hs
    (q.eventVariation hb ha hδ hD hsmall hγ ht ?_ 0 _ _)
  intro i hi j hj
  obtain ⟨x, hx⟩ := (mem_planeBlock_iff hb i).mp hi
  obtain ⟨y, hy⟩ := (mem_planeBlock_iff hs j).mp hj
  rw [← hx, ← hy]
  exact hf _ x.property _ y.property

end Likelihood

end UniqueCFT.StripWindow
end
