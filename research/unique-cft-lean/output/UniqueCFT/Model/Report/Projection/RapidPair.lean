module

public import UniqueCFT.Model.Report.Projection.Rapid
public import UniqueCFT.Lattice.Report.Null.Atom
public import UniqueCFT.Lattice.Report.Null.Actual
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The predicted series has exactly the same pairing with any
finite word as the original field series. The bounded majorant
permits the two passages to infinite limits on the table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Report
open UniqueCFT.Report.Lift (Kernel Local Realized)
open UniqueCFT.Report.Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Topology RealInnerProductSpace Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {K : Kernel P.menu.A} {R Δ : ℝ} {a : ℕ → ℝ}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (h : Realized P μ K)
    (F : boundedSeries μ) (S : Finset Site) (x : Site → P.menu.A)

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem record_vector (hL : Local K R) (μ : FieldLaw) (S : Finset Site) (x : Site → P.menu.A) :
    ∃ v : Ambient μ, ∀ u : Ambient μ, ⟪v,u⟫ =
      ∫ X, u X * Lift.record K S x X ∂μ.toMeasure := by
  let hv := bounded_record hL μ S x
  have hm : MemLp (Lift.record K S x) 2 μ.toMeasure := by
    obtain ⟨B,hB⟩ := hv.bound
    exact MemLp.of_bound hv.measurable B
      (hB.mono fun _ hb => (Real.norm_eq_abs _).trans_le hb)
  refine ⟨hm.toLp _,fun u => ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with X hX
  rw [Real.inner_apply,hX,mul_comm]

theorem mean_record {T : Finset Site} (hST : S ⊆ T) (u : Ambient μ) :
    (∫ y in Report.record S x, mean μ K T y u ∂Lift.table μ hL) =
      ∫ X, u X * Lift.record K S x X ∂μ.toMeasure := by
  let f := (Report.record S x).indicator (fun _ => (1:ℝ))
  have hr : Reads T f := fun _ _ he => Null.record_reads S x _ _ (fun j hj => he j (hST hj))
  let b := x 0
  have hread : Null.readField μ hL b T f =ᵐ[μ.toMeasure] Lift.record K S x := by
    refine (Null.readField_ae μ hL b T f).trans (.of_forall fun X => ?_)
    rw [Null.reading_integral K b hr]
    change (∫ y, (Report.record S x).indicator (fun _ => (1:ℝ)) y
      ∂Lift.conditional K X) = _
    rw [integral_indicator (measurable_record _ _),setIntegral_const,smul_eq_mul,mul_one,
      Measure.real_def,Lift.conditional_record,ENNReal.toReal_ofReal (positive K S x X).le]
  have he := Null.table_mean_pair (μ := μ) hL b hr u
  have hm : (fun y => mean μ K T y u * f y) =
      (Report.record S x).indicator (fun y => mean μ K T y u) := by
    funext y
    by_cases hy : y ∈ Report.record S x <;> simp [f,hy]
  rw [hm,integral_indicator (measurable_record _ _)] at he
  rw [← he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hread] with X hX
  rw [Real.inner_apply,hX,mul_comm]

include h in
theorem predict_layer_pair (j : ℕ) :
    (∫ y in Report.record S x, posterior μ K (F.val j) y ∂Lift.table μ hL) =
      ∫ X, F.val j X * Lift.record K S x X ∂μ.toMeasure := by
  have : Nonempty P.menu.A := ⟨x 0⟩
  obtain ⟨_,b,hb,_⟩ := F.property
  have ht := tendsto_integral_of_dominated_convergence
    (μ := (Lift.table μ hL).restrict (Report.record S x))
    (F := fun m y => mean μ K (box m) y (F.val j)) (fun _ => b j)
    (fun _ => (Null.reads_mean _ _ _ _).measurable.aestronglyMeasurable)
    (integrable_const _) (fun m => .of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (mean_bound hL (hb j) (box m) y))
    (.of_forall (predict_limit hL h F j))
  exact tendsto_nhds_unique (ht.congr' ((eventually_subset_box S).mono fun _ hm =>
    mean_record hL S x hm _)) tendsto_const_nhds

theorem predict_pair :
    (∫ y in Report.record S x, (predict hL h F).val y ∂Lift.table μ hL) =
      ∫ X, (sumSeries hμ hcf F).val X * Lift.record K S x X ∂μ.toMeasure := by
  have : Nonempty P.menu.A := ⟨x 0⟩
  obtain ⟨hl,b,hb,hs⟩ := F.property
  have hs₀ : Summable b := by simpa using hs 0
  have hbound (j : ℕ) (y : Site → P.menu.A) : ‖posterior μ K (F.val j) y‖ ≤ b j :=
    (Real.norm_eq_abs _).trans_le (posterior_bound hL h (inside_extent j) (hl j) (hb j) y)
  let M := (Lift.table μ hL).restrict (Report.record S x)
  have hi (j : ℕ) : Integrable (posterior μ K (F.val j)) M := by
    refine Integrable.of_bound ?_ (b j) (.of_forall (hbound j))
    exact aestronglyMeasurable_of_tendsto_ae atTop (f := fun m y => mean μ K (box m) y (F.val j))
      (fun _ => (Null.reads_mean _ _ _ _).measurable.aestronglyMeasurable)
      (.of_forall (predict_limit hL h F j))
  let g := fun m y => ∑ j ∈ Finset.range m, posterior μ K (F.val j) y
  have hgi (m : ℕ) : Integrable (g m) M := integrable_finsetSum _ fun j _ => hi j
  have ht := tendsto_integral_of_dominated_convergence (μ := M) (F := g)
    (fun _ => ∑' j, b j) (fun m => (hgi m).aestronglyMeasurable) (integrable_const _)
    (fun m => .of_forall fun y => (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j _ => hbound j y).trans
        (hs₀.sum_le_tsum _ fun j _ => (norm_nonneg _).trans (hbound j y))))
    (.of_forall fun y => (predict_absolute hL h F y).hasSum.tendsto_sum_nat)
  obtain ⟨v,hv⟩ := record_vector hL μ S x
  rw [← hv,sumSeries_apply]
  have hu := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ)
    (bounded_rapid F.property).sum.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (ht.congr fun m => ?_) hu
  unfold g M
  rw [integral_finsetSum _ (fun j _ => hi j),inner_sum]
  exact Finset.sum_congr rfl fun j _ => (predict_layer_pair hL h F S x j).trans (hv _).symm

end UniqueCFT.Radial
end
