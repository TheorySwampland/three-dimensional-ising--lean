module

public import UniqueCFT.Lattice.Report.Lift.Table
public import UniqueCFT.Lattice.Report.RegionCylinder

/-! On disjoint finite sets the coins used by an exterior word and
a local statistic are conditionally independent. Thus the exterior
mean is exactly the posterior of the local field reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D MeasureTheory Filter
open scoped Classical

variable {A : Type} [Fintype A] {K : Kernel A} {S T : Finset Site}
    {R : ℝ} {f : (Site → A) → ℝ}

theorem joint_record (hST : Disjoint S T) (a : A) (x : Site → A)
    (z : ↥T → A) (X : TemperedField) :
    record K (S ∪ T) (Instrument.overwrite T x z) X =
      record K T (Update.fill T a z) X * record K S x X := by
  rw [record,Finset.prod_union hST,mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
    (Finset.prod_congr rfl fun j hj => ?_)
  · rw [Instrument.overwrite,dite_eq_left hj,Update.fill,dite_eq_left hj]
  · rw [Instrument.overwrite,dite_eq_right (Finset.disjoint_left.mp hST hj)]

omit [Fintype A] in
theorem fill_of_atom (a : A) (hf : Reads T f) (x : Site → A) :
    f (Update.fill T a (T.restrict x)) = f x :=
  hf _ _ fun j hj => by simp [Update.fill,hj]

theorem reading_partition (a : A) (hf : Reads T f) (x : Site → A) :
    f x = ∑ z : ↥T → A, (atom T z).indicator (fun _ => f (Update.fill T a z)) x := by
  rw [Finset.sum_eq_single (T.restrict x)]
  · rw [Set.indicator_of_mem (show x ∈ atom T (T.restrict x) from rfl),fill_of_atom a hf]
  · exact fun _ _ h => Set.indicator_of_notMem (fun hx => h (Eq.symm hx)) _
  · simp

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : FieldLaw) (hL : Local K R)

theorem table_pair (a : A) (hST : Disjoint S T) (f : (Site → A) → ℝ)
    (hf : Reads T f) (x : Site → A) :
    (∫ y in Report.record S x, f y ∂table μ hL) =
      ∫ X, Null.readField μ hL a T f X * record K S x X ∂μ.toMeasure := by
  let val := fun z : ↥T → A => f (Update.fill T a z)
  let p := fun z : ↥T → A => record K (S ∪ T) (Instrument.overwrite T x z)
  have hi (z : ↥T → A) : Integrable (fun X => p z X * val z) μ.toMeasure :=
    ((Projection.bounded_record hL μ _ _).integrable le_rfl).mul_const _
  have he : (∫ X, Null.readField μ hL a T f X * record K S x X ∂μ.toMeasure) =
      ∫ X, ∑ z, p z X * val z ∂μ.toMeasure := by
    apply integral_congr_ae
    filter_upwards [Null.readField_ae μ hL a T f] with X hX
    rw [hX,Null.reading,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold p val
    rw [joint_record hST a,mul_right_comm]
  rw [he,integral_finsetSum _ (fun z _ => hi z)]
  conv_lhs =>
    arg 2
    ext y
    rw [reading_partition a hf]
  have hz (z : ↥T → A) : IntegrableOn ((atom T z).indicator (fun _ => val z))
      (Report.record S x) (table μ hL) :=
    ((integrable_const _).indicator (measurable_atom z)).integrableOn
  rw [integral_finsetSum _ (fun z _ => hz z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [setIntegral_indicator (measurable_atom z),setIntegral_const,smul_eq_mul,
    Instrument.record_atom hST,table_record,integral_mul_const]
  rfl

end UniqueCFT.Report.Lift
end
