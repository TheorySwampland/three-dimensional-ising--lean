module

public import UniqueCFT.Lattice.Report.Lift.Realized
public import UniqueCFT.Entropy.Contact.SeamIntersect
public import UniqueCFT.Field.Coupling.Dense

/-! Finite posterior expectations for the continuum report. The
likelihood is a product of actual translated single-cell kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open Coupling Lift Entropy.Planar
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] {K : Kernel A} {R : ℝ} {V : Set (Point 2)}
    {μ : FieldLaw} {S : Finset Site} {x : Site → A}

def mass (μ : FieldLaw) (K : Kernel A) (S : Finset Site) (x : Site → A) : ℝ :=
  ∫ X, Lift.record K S x X ∂μ.toMeasure

def mean (μ : FieldLaw) (K : Kernel A) (S : Finset Site) (x : Site → A)
    (u : Lp ℝ 2 μ.toMeasure) : ℝ :=
  (∫ X, u X * Lift.record K S x X ∂μ.toMeasure) / mass μ K S x

def posterior (μ : FieldLaw) (K : Kernel A) (u : Lp ℝ 2 μ.toMeasure) (x : Site → A) : ℝ :=
  limUnder atTop (fun n => mean μ K (box n) x u)

theorem positive (K : Kernel A) (S : Finset Site) (x : Site → A) (X : TemperedField) :
    0 < Lift.record K S x X :=
  Finset.prod_pos fun i _ => (K _).positive (x i)

theorem record_le (K : Kernel A) (S : Finset Site) (x : Site → A) (X : TemperedField) :
    Lift.record K S x X ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => ((K _).positive (x i)).le) (fun _ _ => (K _).le_one _)

theorem recorded (hL : Local K R) (x : Site → A)
    (hV : ∀ i ∈ S, Metric.ball (latticePoint 1 i) R ⊆ V) :
    Measurable[localField V] (Lift.record K S x) := by
  let : MeasurableSpace TemperedField := localField V
  unfold Lift.record
  refine Finset.measurable_prod _ fun i hi => ?_
  have hm := (hL (x i)).comp (measurable_shift_local (latticePoint 1 i) (Metric.ball 0 R))
  refine hm.mono (localField_mono ?_) le_rfl
  rintro _ ⟨z,hz,rfl⟩
  apply hV i hi
  simpa only [Metric.mem_ball,sub_zero,dist_eq_norm,add_sub_cancel_right] using hz

theorem bounded_record (hL : Local K R) (μ : FieldLaw) (S : Finset Site) (x : Site → A) :
    RecordBound μ.toMeasure inferInstance (Lift.record K S x) := by
  refine ⟨((recorded hL x (V := Set.univ) (fun _ _ => Set.subset_univ _)).mono
    (localField_le _) le_rfl).aestronglyMeasurable,1, .of_forall fun X => ?_⟩
  rw [abs_of_pos (positive K S x X)]
  exact record_le K S x X

theorem mass_pos (hL : Local K R) (μ : FieldLaw) (S : Finset Site) (x : Site → A) :
    0 < mass μ K S x := by
  have hs : Function.support (Lift.record K S x) = Set.univ :=
    Set.eq_univ_of_forall fun X => (positive K S x X).ne'
  rw [mass,integral_pos_iff_support_of_nonneg (fun X => (positive K S x X).le)
    ((bounded_record hL μ S x).integrable le_rfl),hs,measure_univ]
  exact zero_lt_one

def localWeight (μ : FieldLaw) (K : Kernel A) (V : Set (Point 2))
    (S : Finset Site) (x : Site → A) : TemperedField → ℝ :=
  fun X => μ.toMeasure[Lift.record K S x | localField V] X / mass μ K S x

theorem localWeight_bound (hL : Local K R) (μ : FieldLaw) (V : Set (Point 2))
    (S : Finset Site) (x : Site → A) :
    RecordBound μ.toMeasure (localField V) (localWeight μ K V S x) := by
  obtain ⟨hm,B,hB⟩ := (bounded_record hL μ S x).cond (localField V)
  refine ⟨?_,B / mass μ K S x,?_⟩
  · unfold localWeight
    simp_rw [div_eq_mul_inv]
    exact hm.mul_const _
  filter_upwards [hB] with X hX
  rw [localWeight,abs_div,abs_of_pos (mass_pos hL μ S x)]
  exact div_le_div_of_nonneg_right hX (mass_pos hL μ S x).le

theorem localWeight_integral (hL : Local K R) (S : Finset Site) (x : Site → A)
    {u : Lp ℝ 2 μ.toMeasure} (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) :
    mean μ K S x u = ∫ X, u X * localWeight μ K V S x X ∂μ.toMeasure := by
  have hi := bounded_record hL μ S x
  have hu' := (Lp.memLp u).integrable (by norm_num)
  have he := condExp_mul_of_aestronglyMeasurable_left
    (mem_lpMeas_iff_aestronglyMeasurable.mp hu) (hi.mul_integrable hu') (hi.integrable le_rfl)
  change (∫ X, (⇑u * Lift.record K S x) X ∂μ.toMeasure) / _ = _
  rw [← integral_condExp (localField_le V),integral_congr_ae he,← integral_div]
  simp only [localWeight,Pi.mul_apply,mul_div_assoc]

end UniqueCFT.Report.Projection
end
