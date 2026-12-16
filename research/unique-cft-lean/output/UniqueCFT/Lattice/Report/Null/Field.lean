module

public import UniqueCFT.Lattice.Report.Projection.Mean
public import UniqueCFT.Lattice.Report.Update

/-! Local observables on the report alphabet give local observables
of the magnetic field by averaging the independent coins. This takes
place before any conditional expectation on a separating sphere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Lift
open scoped Classical

variable {A : Type} [Fintype A] {K : Kernel A} {R B : ℝ} {V : Set (Point 2)}
    {S : Finset Site} {f : (Site → A) → ℝ}

def reading (K : Kernel A) (a : A) (S : Finset Site)
    (f : (Site → A) → ℝ) (X : TemperedField) : ℝ :=
  ∑ z : ↥S → A, Lift.record K S (Update.fill S a z) X * f (Update.fill S a z)

def fieldLaw (K : Kernel A) (S : Finset Site) (X : TemperedField) : Law (↥S → A) :=
  Law.array (fun j : ↥S => K (Coupling.shift (latticePoint 1 j.val) X))

theorem fieldLaw_mass (K : Kernel A) (a : A) (S : Finset Site) (X : TemperedField)
    (z : ↥S → A) :
    (fieldLaw K S X).mass z = Lift.record K S (Update.fill S a z) X := by
  rw [Lift.record,← Finset.prod_coe_sort]
  unfold fieldLaw Law.array
  dsimp only
  exact Finset.prod_congr rfl fun j _ => by rw [Update.fill,dite_eq_left j.property]

theorem reading_mean (K : Kernel A) (a : A) (S : Finset Site)
    (f : (Site → A) → ℝ) (X : TemperedField) :
    reading K a S f X = (fieldLaw K S X).mean (fun z => f (Update.fill S a z)) := by
  rw [reading,Law.mean]
  exact Finset.sum_congr rfl fun z _ => by rw [fieldLaw_mass K a]

theorem reading_bound (K : Kernel A) (a : A) (S : Finset Site)
    (hb : ∀ x, |f x| ≤ B) (X : TemperedField) : |reading K a S f X| ≤ B := by
  rw [reading_mean]
  exact Law.abs_mean_bound _ fun _ => hb _

theorem reading_local (hL : Local K R) (a : A) (f : (Site → A) → ℝ)
    (hV : ∀ i ∈ S, Metric.ball (latticePoint 1 i) R ⊆ V) :
    Measurable[Coupling.localField V] (reading K a S f) := by
  let : MeasurableSpace TemperedField := Coupling.localField V
  unfold reading
  exact Finset.measurable_sum _ fun z _ =>
    (Projection.recorded hL _ hV).mul_const _

theorem reading_measurable (hL : Local K R) (a : A) (S : Finset Site)
    (f : (Site → A) → ℝ) : Measurable (reading K a S f) :=
  (reading_local hL a f (S := S) (V := Set.univ) (fun _ _ => Set.subset_univ _)).mono
    (Coupling.localField_le _) le_rfl

theorem reading_mem (μ : FieldLaw) (hL : Local K R) (a : A) (S : Finset Site)
    (f : (Site → A) → ℝ) : MemLp (reading K a S f) 2 μ.toMeasure := by
  let d := fun z : ↥S → A => |f (Update.fill S a z)|
  refine MemLp.of_bound (reading_measurable hL a S f).aestronglyMeasurable (∑ z, d z)
    (.of_forall fun X => ?_)
  rw [Real.norm_eq_abs,reading_mean]
  exact Law.abs_mean_bound _ (fun z =>
    Finset.single_le_sum (f := d) (fun _ _ => abs_nonneg _) (Finset.mem_univ z))

def readField (μ : FieldLaw) (hL : Local K R) (a : A) (S : Finset Site)
    (f : (Site → A) → ℝ) : Lp ℝ 2 μ.toMeasure :=
  (reading_mem μ hL a S f).toLp _

theorem readField_ae (μ : FieldLaw) (hL : Local K R) (a : A) (S : Finset Site)
    (f : (Site → A) → ℝ) : readField μ hL a S f =ᵐ[μ.toMeasure] reading K a S f :=
  (reading_mem μ hL a S f).coeFn_toLp

end UniqueCFT.Report.Null
end
