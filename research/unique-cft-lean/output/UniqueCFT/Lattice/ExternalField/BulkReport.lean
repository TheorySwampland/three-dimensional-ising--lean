module

public import UniqueCFT.Lattice.ExternalField.ReportMass
public import UniqueCFT.Lattice.ExternalField.ContractOdds
public import UniqueCFT.Lattice.Contact.HitBulk
public import UniqueCFT.Lattice.Observation.ContractField

/-!
# Bulk reporting experiment on a lattice band

The same field law used in the local erasure experiments is realized
once with the central region observed through orthogonal directions.
Only the designated even sites require a lower bound on the dose.
The signal law for this global projection may be any finite mixture.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit (density)
open Erasure Observation MeasureTheory ProbabilityTheory Filter
open scoped Classical RealInnerProductSpace

/-- A realization of the actual field law for the global projection
onto the reporting directions. Auxiliary spaces need not agree with
those used to estimate a single local hit. -/
inductive BulkReport (ν : CriticalState) (D : Finset Site) (μ : Measure (↥D → ℝ))
    (o : Site) (r R d s : ℕ) (δ : ℝ) : Prop where
  | mk {B E Ω : Type} [MeasurableSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype Ω]
      (S : Finset ↥D)
      (hsep : ∀ i ∈ S, r + d ≤ latticeRadius (i.val - o))
      (hc : reportSet D o r R d ⊆ S)
      (H : B → ↥D → ℝ) (mH : ∀ j, Measurable fun z => H z j)
      (w : ↥S → E) (hw : Signal.Orthogonal w)
      (hdose : ∀ i : ↥S, i.val ∈ reportSet D o r R d →
        δ ≤ (s : ℝ) ^ 3 * density ν s * ‖w i‖ ^ 2)
      (ρ : Measure B) [IsProbabilityMeasure ρ] (q : B → Ω → ℝ) (Y : Ω → E)
      (mq : ∀ j, Measurable fun z => q z j) (hq : ∀ z j, 0 ≤ q z j) (sq : ∀ z, ∑ j, q z j = 1)
      (hμ : μ = (densityMeasure (ρ.prod (stdGaussian E))
        (Mixture.conditionalDensity q Y)).map (updated H (Subtype.val : ↥S → ↥D) w))

/-- A uniform upper bound on total normalized hit mass. The projection
constant depends on the aspect ratio and the dose, and the number of
sites contributes only through the square root of the normalized volume. -/
theorem exists_reportMass_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (D : Finset Site) (o : Site) (r R d s K : ℕ) (μ : Measure (↥D → ℝ)),
      b ≤ d → r ≤ k * d → 0 < s → 0 < R → R ≤ K * s →
      BulkReport ν D μ o r R d s δ →
      (∑ x, reportMass ν o r R d s μ x) ≤ B * (K : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨b, C, hb, hC, hcross⟩ := exists_terminal_bound ν k hk
  have hC' := zero_lt_one.trans_le hC
  refine ⟨b, hb, ?_⟩
  intro δ hδ
  refine ⟨Real.sqrt (27 / δ) * |Real.log C| / 2, by positivity, ?_⟩
  intro D o r R d s K μ hd hr hs hR hK h
  cases h with
  | @mk B E Ω _ _ _ _ _ _ _ S hsep hc H mH w hw hdose ρ _ q Y mq hq sq hμ =>
    have hST : Disjoint S (surface D o r) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have he := hsep i hi
      rw [mem_surface.mp hj] at he
      omega
    have hmap : bandLaw o r μ =
        (densityMeasure (ρ.prod (stdGaussian E)) (Mixture.conditionalDensity q Y)).map
          (updated (fun z => contractField (surface D o r) (H z))
            (some ∘ (Subtype.val : ↥S → ↥D)) w) := by
      rw [bandLaw, hμ, Gibbs.map_updated_contract mH hST]
    rw [reportMass_sum]
    refine fieldHit_bulk (bandGraph D o r) none (bandLaw o r μ)
      (Gibbs.measurable_contractField mH (surface D o r)) _ hw
      (S := {none}) (T := S.image Option.some) (Finset.mem_singleton_self _)
      (fun i => Finset.mem_image_of_mem _ i.property) hC'
      (Eventually.of_forall fun z => hcross D o r d hd hr S hsep (H z))
      q Y mq hq sq hmap hs hδ (by norm_num : (0 : ℝ) ≤ 27)
      (reportSet_card D o r d hR hK) ?_
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨⟨x, hc hx⟩, rfl, hdose _ hx⟩

end UniqueCFT.Mixing
end
