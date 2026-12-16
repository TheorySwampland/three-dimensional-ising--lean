module

public import UniqueCFT.Lattice.Contact.HitArray

/-! A single local decomposition, with an arbitrary remote terminal
set contracted to one vertex. No moment assumptions remain beyond the
geometric hypotheses of the two report arrays. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Overlap Erasure Mixture Mixing Contact Filter
open scoped RealInnerProductSpace

variable {ν : CriticalState} {D : Finset Site} {P : Finset ↥D} {m : ↥D}
    {μ : Measure (↥D → ℝ)} {s q b : ℕ} {L p d C A K₀ : ℝ}

theorem LocalReport.hit {J : Finset (Option ↥D)}
    (h : LocalReport ν D μ P m (b * s) L d p)
    (hd : DoseThreshold ν L (erasureTolerance p) d)
    (hp : 1 < p) (hL : 2 ≤ L) (hA : 0 ≤ A) (harm : ArmError ν A)
    (hb : 4 * q ≤ b) (hC : 1 ≤ C)
    (hm : HitBound ν b q C) (h4 : WindowFourth ν (3 * q) b K₀)
    (hs : 0 < s) (hD : Grid.translate m.val (box (b * s)) ⊆ D)
    (haway : ∀ i, latticeRadius (i - m.val) ≤ b * s → gridSite m i ∉ P)
    (hJ : J ⊆ window (contractVertex P ∘ gridSite m) m.val s) :
    let G := contractGraph (Grid.graph D) P
    let M := max (erasureCost p A (momentCost (4 * p) A)) K₀
    fieldHit G none (μ.map (contractField P)) J ≤ M ^ 2 * (C * M ^ 2) *
      (∑ i ∈ receiver (contractVertex P ∘ gridSite m) m.val q s,
        fieldHit G none (μ.map (contractField P)) {i} / volumeScale ν s) ^ (rate p ^ 4) := by
  cases h with
  | @mk B E _ _ _ _ _ _ _ _ _ _ I S U H v a w u l t hl ht mH hv ha hw hu
      hvis hdiam hdiam' hm' hi hsep hH hzero hμ =>
    have hSP : Disjoint S P := by
      refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
      have hn := hsep i h₁ i h₂
      rw [sub_self, latticeRadius_eq_zero.mpr rfl] at hn
      omega
    have he := (arrayGeometry_contract hsep hH).estimates hd hp hL hl ht hA harm
      (measurable_contractField mH P) hv ha hw hu hvis hdiam hdiam' hm' hi
    have hz (z : B) (i : Site) (hi : latticeRadius (i - m.val) ≤ b * s) :
        contractField P (H z) ((contractVertex P ∘ gridSite m) i) = 0 := by
      have hnot := haway i hi
      simp only [Function.comp_apply, contractVertex, ite_eq_right hnot, contractField_some]
      exact hzero z (gridSite m i) (by rwa [gridSite_val m hD i hi])
    have hwin := (intact_grid m hD).contract haway
    refine fieldHit_le_receiver (contractGraph (Grid.graph D) P) none (μ.map (contractField P))
      (measurable_contractField mH P) (some ∘ (Subtype.val : ↥S → ↥D)) hw
      hb hC hm h4 hs hwin hJ (outside_contract haway) (Eventually.of_forall hz) he ?_
    rw [hμ]
    exact map_updated_contract mH hSP w _

end UniqueCFT.Observation.Gibbs
end
