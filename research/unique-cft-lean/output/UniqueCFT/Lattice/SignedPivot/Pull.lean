module

public import UniqueCFT.Lattice.SignedPivot.Total
public import UniqueCFT.Lattice.SignedPivot.Band
public import UniqueCFT.Lattice.SignedPivot.Product

/-! Pull the local density theorem for positive exponential probes back
to the coupled realization. Two independent copies give a finite sum
of products in the fixed annuli. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
open Report.Collar UniqueCFT.Transfer Entropy.Kosaki

variable {n : ℕ → ℕ} {x y z : ℝ}

open Submodule

def family (μ : FieldLaw) (x y : ℝ) :=
  (bulkMap μ) '' expVectors μ (band x y)

lemma from_field {u : Lp ℝ 2 (law μ)} (hu : u ∈ bandSpace μ x y) :
    ∃ v ∈ lpMeas ℝ ℝ (localField (band x y)) 2 μ.toMeasure, bulkMap μ v = u := by
  obtain ⟨f, hf, huf⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  obtain ⟨g, hg, hfg⟩ := Measurable.exists_eq_measurable_comp
    (mY := localField (band x y)) (f := Prod.fst) hf.measurable
  have hm : AEStronglyMeasurable g ((law μ).map Prod.fst) :=
    (hg.mono (localField_le _) le_rfl).aestronglyMeasurable
  have hu' : u =ᵐ[law μ] g ∘ Prod.fst := huf.trans (EventuallyEq.of_eq hfg)
  have hv : MemLp g 2 μ.toMeasure := by
    have h : MemLp g 2 ((law μ).map Prod.fst) :=
      (memLp_map_measure_iff hm (limit_law μ).measurable.aemeasurable).mpr
        ((Lp.memLp u).ae_eq hu')
    rw [(limit_law μ).map_eq] at h
    exact h
  refine ⟨hv.toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨g,hg.stronglyMeasurable,hv.coeFn_toLp⟩, ?_⟩
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ (limit_law μ)).trans
    (((limit_law μ).quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp).trans hu'.symm))

theorem family_total (hμ : IsSubsequentialScalingLimit ν p a μ) (x y : ℝ) :
    bandSpace μ x y ≤ (span ℝ (family μ x y)).topologicalClosure := by
  let N := (span ℝ (family μ x y)).topologicalClosure
  have hs : span ℝ (expVectors μ (band x y)) ≤ N.comap (bulkMap μ).toLinearMap := by
    apply span_le.mpr
    intro u hu
    exact le_topologicalClosure _ (subset_span (s := family μ x y) ⟨u,hu,rfl⟩)
  have hc : IsClosed (N.comap (bulkMap μ).toLinearMap : Set (Lp ℝ 2 μ.toMeasure)) :=
    (isClosed_topologicalClosure _).preimage (bulkMap μ).continuous
  intro u hu
  obtain ⟨v, hv, rfl⟩ := from_field hu
  exact topologicalClosure_minimal _ hs hc (exp_total hμ (band_open x y) hv)

theorem approximating_products (w : Realization ν p a μ) (hu : Physical a n 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (u v : Fin m → Lp ℝ 2 μ.toMeasure),
      (∀ i, u i ∈ expVectors μ (band (1/2) 1)) ∧
      (∀ i, v i ∈ expVectors μ (band 2 3)) ∧
      ∀ᶠ j in atTop, dist (remoteVector (copies w) (inner ∘ n) (outer ∘ n) j)
        (∑ i, c i • productVector (bulkMap μ (u i)) (bulkMap μ (v i))) < δ := by
  obtain ⟨L,hL,hL'⟩ := density_in_bands w hu
  obtain ⟨m,c,X,hX,hx⟩ := finite_span
    (product_total (family_total w.limit _ _) (family_total w.limit _ _) hL) (half_pos hd)
  have hh (i : Fin m) :
      ∃ u ∈ expVectors μ (band (1/2) 1), ∃ v ∈ expVectors μ (band 2 3),
        X i = productVector (bulkMap μ u) (bulkMap μ v) := by
    obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,he⟩ := hX i
    exact ⟨u,hu,v,hv,he⟩
  choose u hu v hv he using hh
  refine ⟨m,c,u,v,hu,hv,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hL' _ (half_pos hd)] with j hj
  simp_rw [← he]
  exact (dist_triangle _ L _).trans_lt ((add_lt_add hj hx).trans_eq (add_halves _))

end UniqueCFT.SignedPivot
end
