module

public import UniqueCFT.Conformal.Radial.MarkShift
public import UniqueCFT.Lattice.Report.Lift.TableShift
public import UniqueCFT.Lattice.Report.Projection.Instrument
public import UniqueCFT.Lattice.Report.Null.BoundedPosterior
public import UniqueCFT.Model.Report.Null.Correlation
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! The infinite table correlation of two bounded local magnetic tests
is the limit of the products of their finite posterior means. The
uniform defect estimate thus survives full-table prediction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter
open QFTModel.Ising3D.QuantumFieldTheory Report Report.Lift Report.Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Topology Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {U V : Set (Point 2)} {u G : Ambient μ}

include h hL

theorem mean_product_limit (hu : u ∈ localSpace μ U) (hG : G ∈ localSpace μ V)
    (hU : Bornology.IsBounded U) (hV : Bornology.IsBounded V)
    (h₁ : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ A) (h₂ : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) :
    Tendsto (fun j : ℕ => ∫ x, mean μ K (box j) x u * mean μ K (box j) x G ∂table μ hL)
      atTop (𝓝 (∫ x, posterior μ K u x * posterior μ K G x ∂table μ hL)) := by
  have : Nonempty P.menu.A := (K 0).nonempty
  obtain ⟨_,hu'⟩ := physical_uniform h U hU
  obtain ⟨_,hG'⟩ := physical_uniform h V hV
  refine tendsto_integral_of_dominated_convergence (fun _ => A*B) (fun j => ?_)
    (integrable_const _) (fun j => .of_forall fun x => ?_)
    (.of_forall fun x => (hu'.limit hu x).mul (hG'.limit hG x))
  · exact ((Null.reads_mean μ K (box j) u).measurable.mul
      (Null.reads_mean μ K (box j) G).measurable).aestronglyMeasurable
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (Projection.mean_bound hL h₁ _ _) (Projection.mean_bound hL h₂ _ _)
    (abs_nonneg _) ((abs_nonneg _).trans (Projection.mean_bound hL h₁ (box j) x))

theorem posterior_defect {k : ℕ} (hk : 10 ≤ k) (hu : u ∈ localSpace μ (inside 1))
    (hG : G ∈ localSpace μ (outside (8*(k:ℝ))))
    (hv : G ∈ localSpace μ V) (hV : Bornology.IsBounded V)
    (hA : 0 < A) (hB : 0 < B) (h₁ : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ A)
    (h₂ : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) :
    |⟪u,G⟫ - ∫ x, posterior μ K u x * posterior μ K G x ∂table μ hL| ≤
      A*B*(3*Reach.budget (k/2) (box (2*k)) (box (2*k))) := by
  obtain ⟨a⟩ := (K 0).nonempty
  have hk' : 10 ≤ (k:ℝ) := by exact_mod_cast hk
  have hr : (1:ℝ) ≤ (k:ℝ)/4 := by linarith
  have ht := mean_product_limit h hL hu hv bounded_unit hV h₁ h₂
  apply le_of_tendsto (ht.const_sub ⟪u,G⟫).abs
  filter_upwards [eventually_subset_box (box (2*k))] with j hj
  change box (2*k) ⊆ box j at hj
  have he := Null.covariance_integral h hL a hk hr hj u G hu hG hA hB h₁ h₂
  rw [Null.table_mean_pair hL a (Null.reads_mean μ K (box j) G) u] at he
  exact he

end UniqueCFT.Radial.Mark
end
