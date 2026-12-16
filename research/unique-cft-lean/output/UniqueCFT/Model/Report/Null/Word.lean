module

public import UniqueCFT.Model.Report.Projection.Fine
public import UniqueCFT.Lattice.Report.Null.FieldPair
public import UniqueCFT.Lattice.Report.Null.Transfer
public import UniqueCFT.Lattice.Report.Lift.Sound
import UniqueCFT.Lattice.Report.Lift.Pair
import UniqueCFT.Lattice.Report.Lift.Width
import UniqueCFT.Lattice.Report.Insertion.Record
import UniqueCFT.Lattice.Report.Projection.Fold
import NonzeroQFT.AtlasUpperCubeGeometry

/-! An exterior cylinder tested against a reversed finite reading.
The fine cells of the cylinder miss the reading, so the stationary
field update turns the reverse calculation into one dilation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (move move_ae sample_fine)
open _root_.UniqueCFT.Report.Radial (Step Space Weight)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    {D : Step P n w a} {u : Space P.menu.A}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ : ℝ}

theorem word (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hm : Mixed s W μ K) (hY : Mixed (fun j => s j*n) Y μ K)
    (hL : Local K R) (hr : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (stable : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    {k : ℕ} {φ : (Site → P.menu.A) → ℝ} (hφ : Reads (box k) φ)
    {O : Finset Site} (hd : Disjoint O (box k)) (x : Site → P.menu.A) :
    (∫ y in Report.record O x, D.reverse u φ y ∂table μ hL) =
      ∫ X, move hcf.1 (Real.log (n:ℝ)) (readField μ hL a (box k) φ) X *
        Lift.record K O x X ∂μ.toMeasure := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  have hdis : Disjoint (cells n O) (box k) := by
    refine Finset.disjoint_left.mpr fun i hi hk => ?_
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    have hi' : i ∈ box (n*k) := mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hk).trans (Nat.le_mul_of_pos_left _ D.positive))
    exact Finset.disjoint_left.mp hd hj
      ((Response.Block.owner_eq D.positive hij) ▸ cell_inside D.positive hi')
  have hK : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X := by
    rw [tendsto_nhds_unique hu (hm.tendsto_radial w a)]
    exact stable
  have hg := factor_reads D u O x
  let J := cells n O ∪ box k
  let G := fun z => factor D u O x z * φ z
  have hG : Reads J G := fun z v hz => congrArg₂ (· * ·)
    (hg z v fun i hi => hz i (Finset.mem_union_left _ hi))
    (hφ z v fun i hi => hz i (Finset.mem_union_right _ hi))
  rw [hm.reverse_word hY hL hr hu hφ.continuous O x]
  have hem : Report.record ∅ x = Set.univ := by ext; simp [Report.record]
  have he := table_pair μ hL a (Finset.disjoint_empty_left J) G hG x
  rw [hem,setIntegral_univ] at he
  refine he.trans (Eq.trans (b := ∫ X, reading K a J G X ∂μ.toMeasure) ?_ ?_)
  · apply integral_congr_ae
    filter_upwards [readField_ae μ hL a J G] with X hX
    simp only [hX,Lift.record,Finset.prod_empty,mul_one]
  have hp := fine_preserving hcf.1 D.positive
  have hc := hp.quasiMeasurePreserving.ae_eq_comp (readField_ae μ hL a (box k) φ)
  conv_lhs =>
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      (reading_measurable hL a J G).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hc,reading_factor hμ D u hK,
    move_ae hcf.1 (Real.log (n:ℝ)) (readField μ hL a (box k) φ)] with X hX hF hm'
  dsimp only [Function.comp_apply] at hX hm'
  dsimp only [G,J]
  rw [Projection.reading_mul K a hg hφ hdis Finset.subset_union_left
    Finset.subset_union_right,hF O x,hm',sample_fine D.positive,hX,mul_comm]

end UniqueCFT.Report.Null
end
