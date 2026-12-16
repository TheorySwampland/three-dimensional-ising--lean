module

public import UniqueCFT.Lattice.Contact.FieldProduct
public import UniqueCFT.Lattice.ExternalField.BandMeasurable

/-! Positive product estimates for arbitrary disjoint open annuli in a
single Gaussian report. Common boundary surfaces contribute no noise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Observation Observation.Gibbs
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid IsingI.Harnack
open scoped RealInnerProductSpace

variable {D U : Finset Site}

theorem integrable_band_product (o : Site) (r : ℕ → ℕ) (I : Finset ℕ)
    (hr : ∀ i ∈ I, r i < r (i+1))
    (μ : Measure (↥D → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun g => ∏ i ∈ I, bandCost D o (r i) (r (i+1)) g) μ := by
  have hm := Finset.measurable_fun_prod I
    (fun i _ => measurable_bandCost D o (r i) (r (i+1)))
  refine Integrable.of_bound hm.aestronglyMeasurable
    (∏ i ∈ I, bandCost D o (r i) (r (i+1)) 0) (.of_forall fun g => ?_)
  have hp := fun i hi => bandCost_nonneg o (hr i hi) g
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg hp)]
  exact Finset.prod_le_prod₀ hp (fun i hi => bandCost_le_zero_field o (hr i hi) g)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {v : ↥D → E} {u : ↥U → E}

/-- The cost of each selected annulus depends only on its own Gaussian
coordinates and on the indicated input spins. No restriction is imposed
on the report outside the selected annuli. -/
theorem band_product_bound (o : Site) (r : ℕ → ℕ) (I : Finset ℕ) (T : ℕ → Finset ↥U)
    {C : ℝ} (hv : Signal.Orthogonal v) (hr : ∀ i ∈ I, r i < r (i+1))
    (hgap : ∀ i ∈ I, ∀ j ∈ I, i < j → r (i+1) ≤ r j)
    (hvis : ∀ i ∈ I, ∀ x : ↥D, r i < latticeRadius (x.val - o) →
      latticeRadius (x.val - o) < r (i+1) → ∀ y ∉ T i, ⟪v x, u y⟫ = 0)
    (hprod : SpinProductBound (coupling (graph U)) 0 I T C) :
    (∫ g, ∏ i ∈ I, bandCost D o (r i) (r (i+1)) g ∂arrayFieldLaw v u) ≤
      C ^ I.card * ∏ i ∈ I, ∫ g, bandCost D o (r i) (r (i+1)) g ∂arrayFieldLaw v u := by
  let S (i : ℕ) := Finset.univ.filter fun x : ↥D =>
    r i < latticeRadius (x.val - o) ∧ latticeRadius (x.val - o) < r (i+1)
  have hd : (I : Set ℕ).Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hxi).2
    obtain ⟨h₃, h₄⟩ := (Finset.mem_filter.mp hxj).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact (h₂.trans_le (hgap i hi j hj h)).not_ge h₃.le
    · exact (h₄.trans_le (hgap j hj i hi h)).not_ge h₁.le
  refine integral_prod_arrayFieldLaw_le hv hd ?_ hprod
    (fun i _ => measurable_bandCost D o (r i) (r (i+1))) ?_
    (fun i h => bandCost_nonneg o (hr i h)) (fun i h => integrable_bandCost o (hr i h) _)
    (integrable_band_product o r I hr _)
  · intro i hi x hx
    obtain ⟨hl, hu⟩ := (Finset.mem_filter.mp hx).2
    exact hvis i hi x hl hu
  · intro i hi g f h
    exact bandCost_local o (hr i hi) fun x hl hu =>
      h x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hu⟩)

end UniqueCFT.Mixing
end
