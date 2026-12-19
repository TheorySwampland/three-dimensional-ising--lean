module

public import UniqueCFT.Conformal.Radial.ProductLocal
public import StressTensor.Shear.Matrix.Bound

/-! Products of radial magnetic points on a common sphere radius. Every
finite product has a bounded representative local to its supporting balls. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Density

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Shear.Element (point point_bounded point_inside point_bound)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ s : ℝ} {n : ℕ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)
    {u : Space μ} {y : Config 2 n}

theorem product_memLp (hu : Mode hs Δ u) (y : Config 2 n) (s : ℝ) :
    MemLp (fun ω => ∏ i, point hμ hs u (y i) s ω) 2 μ.toMeasure := by
  obtain ⟨G, he, _⟩ := bounded_product (μ := μ) Finset.univ
    (fun i => point hμ hs u (y i) s) (fun i => point_bounded hμ hs hu (y i) s)
  exact (Lp.memLp G).ae_eq he

/-- The empty product and all finite products are taken on the original law. -/
def magneticProduct (u : Space μ) (hu : Mode hs Δ u) (y : Config 2 n) (s : ℝ) : Ambient μ :=
  (product_memLp hμ hs hu y s).toLp _

theorem magneticProduct_ae (hu : Mode hs Δ u) (y : Config 2 n) (s : ℝ) :
    magneticProduct hμ hs u hu y s =ᵐ[μ.toMeasure] fun ω => ∏ i, point hμ hs u (y i) s ω :=
  (product_memLp hμ hs hu y s).coeFn_toLp

theorem magneticProduct_local (hu : Mode hs Δ u) (hs' : 0 < s) {U : Set (Point 2)}
    (hU : ∀ i, insideAt (y i) s ⊆ U) :
    magneticProduct hμ hs u hu y s ∈ localSpace μ U := by
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((local_product_measurable Finset.univ (μ := μ) (fun i => point hμ hs u (y i) s)
      ?_).congr (magneticProduct_ae hμ hs hu y s).symm)
  exact fun i _ => localSpace_mono μ (hU i) (point_inside hμ hs u _ hs')

theorem inner_magneticProduct (hu : Mode hs Δ u) (F : Ambient μ) (y : Config 2 n) (s : ℝ) :
    ⟪F, magneticProduct hμ hs u hu y s⟫ =
      ∫ ω, F ω * ∏ i, point hμ hs u (y i) s ω ∂μ.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [magneticProduct_ae hμ hs hu y s] with ω he
  rw [Real.inner_apply, he]

theorem magneticProduct_bounded (hu : Mode hs Δ u) (y : Config 2 n) (s : ℝ) :
    Bounded (magneticProduct hμ hs u hu y s) := by
  obtain ⟨C, _, hC⟩ := point_bound hμ hs hu s
  have hb := bounded_product_bound (μ := μ) Finset.univ (fun i => point hμ hs u (y i) s)
    (fun _ => C) (fun i => hC (y i))
  refine ⟨∏ _ : Fin n, C, ?_⟩
  filter_upwards [magneticProduct_ae hμ hs hu y s, hb] with ω he hh
  exact (congrArg abs he).trans_le hh

end StressTensor.IsingIII.RadialSpin.Odd.Density
end
