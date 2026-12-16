module

public import UniqueCFT.Conformal.Domain.Gibbs
public import UniqueCFT.Lattice.Mirror.Limit

/-! Domination by the product of the true infinite-volume marginals.
One spin block has bounded diameter relative to the gap. The other
block is arbitrary and may meet any number of spatial cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open scoped Classical Topology

private def selected (N : ℕ) (S : Finset Site) : Finset ↥(box N) :=
  Finset.univ.filter fun i => i.val ∈ S

private theorem selected_iff {N : ℕ} {S : Finset Site} {i : ↥(box N)} :
    i ∈ selected N S ↔ i.val ∈ S := by
  simp [selected]

private theorem selected_local {S : Finset Site} {F : SpinConfiguration → ℝ}
    (h : SpinLocal S F) (N : ℕ) :
    SpinLocal (selected N S) (fun σ => F (extendSpin (box N) σ)) := by
  intro σ τ he
  apply h
  intro i hi
  by_cases ht : i ∈ box N
  · simp only [extendSpin, dite_eq_left ht]
    exact he _ (selected_iff.mpr hi)
  · simp [extendSpin,ht]

theorem exists_spin_product (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (o : Site) (r : ℕ), b ≤ r → ∀ S T : Finset Site,
      (∀ i ∈ S, latticeRadius (i - o) ≤ k * r) →
      (∀ i ∈ S, ∀ j ∈ T, r ≤ latticeRadius (j-i)) →
      ∀ F G : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T G →
        (∀ σ, 0 ≤ F σ) → (∀ σ, 0 ≤ G σ) →
        (∫ σ, F σ * G σ ∂ν.val.toMeasure) ≤
          C * (∫ σ, F σ ∂ν.val.toMeasure) * ∫ σ, G σ ∂ν.val.toMeasure := by
  obtain ⟨b,C,hb,hC,h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b,C,hb,hC,?_⟩
  intro o r hr S T hS hT F G hf hg hF hG
  apply le_of_tendsto_of_tendsto (tendsto_box_pair ν hf hg)
    (((tendsto_box_average ν hf).const_mul C).mul (tendsto_box_average ν hg))
  refine Eventually.of_forall fun N => ?_
  have he := h (box N) o r hr (selected N S) (selected N T)
    (fun i hi => hS _ (selected_iff.mp hi))
    (fun i hi j hj => hT _ (selected_iff.mp hi) _ (selected_iff.mp hj)) 0
  exact average_mul_le_of_crossRatio he hC (selected_local hf N) (selected_local hg N)
    (fun _ => hF _) (fun _ => hG _)

end UniqueCFT.Diamond.Domain
end
