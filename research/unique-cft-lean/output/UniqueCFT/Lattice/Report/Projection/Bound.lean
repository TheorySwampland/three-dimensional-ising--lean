module

public import UniqueCFT.Lattice.Report.Projection.Mean
public import UniqueCFT.Lattice.Report.Projection.Exterior
public import UniqueCFT.Lattice.Reserve.Separated
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Uniform domination of local posterior densities. The number
of removed factors depends only on the chosen physical window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Lift Entropy.Planar
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} [Fintype A] {K : Kernel A} {R m : ℝ} {V : Set (Point 2)}
    {μ : FieldLaw} {S : Finset Site} {x : Site → A}
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

theorem erase_comparison (hF : Floor K m) (hm : 0 < m)
    (S T : Finset Site) (x : Site → A) (X : TemperedField) :
    m^T.card * Lift.record K (S \ T) x X ≤ Lift.record K S x X ∧
      Lift.record K S x X ≤ Lift.record K (S \ T) x X := by
  have hmul : Lift.record K S x X =
      Lift.record K (S ∩ T) x X * Lift.record K (S \ T) x X :=
    (Finset.prod_inter_mul_prod_sdiff S T _).symm
  have h₁ : m ≤ 1 := (hF X (x 0)).trans ((K X).le_one _)
  rw [hmul]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (positive _ _ _ _).le,
    mul_le_of_le_one_left (positive _ _ _ _).le (record_le K _ x X)⟩
  refine (pow_le_pow_of_le_one hm.le h₁ (Finset.card_le_card
    (Finset.inter_subset_right (s₁ := S) (s₂ := T)))).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hm.le) (fun _ _ => hF _ _)

theorem mass_comparison (hL : Local K R) (hF : Floor K m) (hm : 0 < m)
    (μ : FieldLaw) (S T : Finset Site) (x : Site → A) :
    m^T.card * mass μ K (S \ T) x ≤ mass μ K S x := by
  rw [mass,← integral_const_mul]
  exact integral_mono (((bounded_record hL μ (S \ T) x).integrable le_rfl).const_mul _)
    ((bounded_record hL μ S x).integrable le_rfl)
    (fun X => (erase_comparison hF hm S T x X).1)

theorem exists_exterior (hV : Bornology.IsBounded V) (R : ℝ) :
    ∃ (T : Finset Site) (U : Set (Point 2)),
      (∀ i ∉ T, Metric.ball (latticePoint 1 i) R ⊆ U) ∧
      ∀ x ∈ V, ∀ y ∈ U, 1 ≤ dist x y := by
  obtain ⟨b,hb⟩ := isBounded_iff_forall_norm_le.mp hV
  obtain ⟨k,hk⟩ := exists_nat_gt (b + R + 1)
  refine ⟨box k,{y | b+1 ≤ ‖y‖},?_,?_⟩
  · intro i hi y hy
    have h : (k : ℝ) < latticeRadius i :=
      Nat.cast_lt.mpr (lt_of_not_ge fun h => hi (mem_box_iff_latticeRadius_le.mpr h))
    have hn := norm_sub_norm_le (latticePoint 1 i) y
    rw [Annulus.physical_norm zero_lt_one,one_mul,← dist_eq_norm,dist_comm] at hn
    exact show b+1 ≤ ‖y‖ from by linarith only [h,hk,hn,Metric.mem_ball.mp hy]
  intro x hx y hy
  rw [dist_comm,dist_eq_norm]
  exact le_trans (by linarith only [hb x hx,show b+1 ≤ ‖y‖ from hy]) (norm_sub_norm_le y x)

theorem localWeight_uniform (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hV : Bornology.IsBounded V) (hL : Local K R) (hF : Floor K m) (hm : 0 < m) :
    ∃ B : ℝ, 0 < B ∧ ∀ S x, ∀ᵐ X ∂μ.toMeasure, |localWeight μ K V S x X| ≤ B := by
  obtain ⟨T,U,hT,hU⟩ := exists_exterior hV R
  obtain ⟨C,hC,h⟩ := exists_separated_events hμ hV ⟨1,zero_lt_one,hU⟩
  have hcp := zero_lt_one.trans_le hC
  refine ⟨C / m^T.card,by positivity,fun S x => ?_⟩
  have hw : RecordBound μ.toMeasure (localField U) (Lift.record K (S \ T) x) :=
    ⟨(recorded hL x (fun i hi => hT i (Finset.mem_sdiff.mp hi).2)).aestronglyMeasurable,
      (bounded_record hL μ _ _).bound⟩
  have hb := exterior_cond (localField_le V) (localField_le U)
    (fun A B hA hB => (h A B hA hB).2) hw (fun X => (positive _ _ _ X).le)
  have hi := (bounded_record hL μ S x).integrable le_rfl
  have hu := condExp_mono (m := localField V) hi (hw.integrable (localField_le U))
    (.of_forall fun X => (erase_comparison hF hm S T x X).2)
  have hn := condExp_nonneg (m := localField V) (μ := μ.toMeasure)
    (show 0 ≤ᵐ[μ.toMeasure] Lift.record K S x from .of_forall fun X => (positive _ _ _ X).le)
  filter_upwards [hn,hu,hb] with X hn' hu' hb'
  rw [localWeight,abs_of_nonneg (div_nonneg hn' (mass_pos hL μ S x).le),
    div_le_div_iff₀ (mass_pos hL μ S x) (pow_pos hm _)]
  apply le_trans (mul_le_mul_of_nonneg_right (hu'.trans hb') (pow_pos hm _).le)
  rw [mul_assoc,mul_comm _ (m^T.card)]
  exact mul_le_mul_of_nonneg_left (mass_comparison hL hF hm μ S T x) hcp.le

end UniqueCFT.Report.Projection

namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open Coupling Lift Entropy.Planar
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] {K : Kernel A} {R : ℝ} {V : Set (Point 2)}
    {μ : FieldLaw} {S : Finset Site} {x : Site → A}
    (hL : Local K R)

include hL in
theorem localWeight_mem (μ : FieldLaw) (V : Set (Point 2)) (S : Finset Site) (x : Site → A) :
    MemLp (localWeight μ K V S x) 2 μ.toMeasure := by
  obtain ⟨h,B,hB⟩ := (localWeight_bound hL μ V S x).mono (localField_le V)
  exact MemLp.of_bound h B (hB.mono fun X hX => (Real.norm_eq_abs _).trans_le hX)

def density (hL : Local K R) (μ : FieldLaw) (V : Set (Point 2))
    (S : Finset Site) (x : Site → A) : Lp ℝ 2 μ.toMeasure :=
  (localWeight_mem hL μ V S x).toLp _

theorem density_ae (μ : FieldLaw) (V : Set (Point 2))
    (S : Finset Site) (x : Site → A) :
    density hL μ V S x =ᵐ[μ.toMeasure] localWeight μ K V S x :=
  (localWeight_mem hL μ V S x).coeFn_toLp

theorem density_local (μ : FieldLaw) (V : Set (Point 2))
    (S : Finset Site) (x : Site → A) :
    density hL μ V S x ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((localWeight_bound hL μ V S x).measurable.congr (density_ae hL μ V S x).symm)

theorem mean_eq (S : Finset Site) (x : Site → A) {u : Lp ℝ 2 μ.toMeasure}
    (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) :
    mean μ K S x u = ⟪density hL μ V S x,u⟫ := by
  rw [localWeight_integral hL S x hu,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [density_ae hL μ V S x] with X hX
  rw [Real.inner_apply,hX,mul_comm]

theorem density_norm {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ X ∂μ.toMeasure, |localWeight μ K V S x X| ≤ B) :
    ‖density hL μ V S x‖ ≤ B := by
  have hd : ∀ᵐ X ∂μ.toMeasure, ‖density hL μ V S x X‖ ≤ B := by
    filter_upwards [density_ae hL μ V S x,hb] with X hX hb'
    rw [Real.norm_eq_abs,hX]
    exact hb'
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB hd

end UniqueCFT.Report.Projection
end
