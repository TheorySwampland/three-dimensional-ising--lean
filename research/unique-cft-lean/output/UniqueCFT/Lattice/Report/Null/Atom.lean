module

public import UniqueCFT.Lattice.Report.Null.Criterion
public import UniqueCFT.Lattice.Report.Null.Move
public import UniqueCFT.Lattice.Report.Lift.Pair

/-! A posterior reading at a finite table has the exact same pairing
with every function of that table as the original field observable.
A second identity moves a resampling past every exterior function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Filter QFTModel.Ising3D Lift
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {S O : Finset Site} {f g : (Site → A) → ℝ} {m : Measure (Site → A)}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem atom_fill (a : A) (z : ↥S → A) : atom S z = Report.record S (Update.fill S a z) := by
  ext x
  constructor
  · intro hx i hi
    rw [Update.fill,dite_eq_left hi]
    exact congrFun (show S.restrict x = z from hx) ⟨i,hi⟩
  intro hx
  exact funext fun i => (hx i.val i.property).trans (by rw [Update.fill,dite_eq_left i.property])

theorem integral_record_expand (a : A) (hg : Reads S g) (hf : Integrable f m) :
    (∫ x, f x * g x ∂m) =
      ∑ z : ↥S → A, (∫ x in Report.record S (Update.fill S a z), f x ∂m) * g (Update.fill S a z) := by
  let G (z : ↥S → A) := fun x => f x * g (Update.fill S a z)
  have he (x : Site → A) : f x * g x = ∑ z : ↥S → A, (atom S z).indicator (G z) x := by
    rw [Finset.sum_eq_single_of_mem (S.restrict x) (Finset.mem_univ _),
      Set.indicator_of_mem (show x ∈ atom S (S.restrict x) from rfl)]
    · exact congrArg (f x * ·) (fill_of_atom a hg x).symm
    exact fun z _ hz => Set.indicator_of_notMem (fun hx => hz (Eq.symm hx)) _
  have hi (z : ↥S → A) : Integrable ((atom S z).indicator (G z)) m :=
    (hf.mul_const _).indicator (measurable_atom _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun z _ => hi z)]
  exact Finset.sum_congr rfl fun z _ => by
    rw [integral_indicator (measurable_atom _),atom_fill a]
    exact integral_mul_const _ _

variable {K : Kernel A} {R : ℝ} {μ : FieldLaw}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem reads_mean (μ : FieldLaw) (K : Kernel A) (S : Finset Site) (u : Lp ℝ 2 μ.toMeasure) :
    Reads S (fun x => Projection.mean μ K S x u) := by
  intro x y h
  have he : Lift.record K S x = Lift.record K S y := by
    funext X
    exact Finset.prod_congr rfl fun i hi => by rw [h i hi]
  change Projection.mean μ K S x u = Projection.mean μ K S y u
  rw [Projection.mean,Projection.mean,Projection.mass,Projection.mass,he]

theorem table_mean_pair (hL : Local K R) (a : A) (hf : Reads S f) (u : Lp ℝ 2 μ.toMeasure) :
    ⟪readField μ hL a S f,u⟫ =
      ∫ x, Projection.mean μ K S x u * f x ∂table μ hL := by
  let _ : Nonempty A := ⟨a⟩
  have hi : Integrable (fun x => Projection.mean μ K S x u) (table μ hL) := by
    let _ : TopologicalSpace A := ⊥
    let _ : DiscreteTopology A := ⟨rfl⟩
    exact integrable_reading _ (reads_mean μ K S u).continuous
  let z := Update.fill S a
  have hj (t : ↥S → A) :
      Integrable (fun X => u X * Lift.record K S (z t) X * f (z t)) μ.toMeasure := by
    have hu := (Lp.memLp u).integrable (by norm_num)
    have hh := (Projection.bounded_record hL μ S (z t)).mul_integrable hu
    exact hh.mul_const (f (z t))
  rw [integral_record_expand a hf hi,L2.inner_def]
  refine Eq.trans (b := ∫ X, ∑ t : ↥S → A, u X * Lift.record K S (z t) X * f (z t) ∂μ.toMeasure)
    (integral_congr_ae ?_) ?_
  · filter_upwards [readField_ae μ hL a S f] with X hX
    rw [Real.inner_apply,hX,reading,mul_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [integral_finsetSum _ (fun t _ => hj t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : (∫ x in Report.record S (z t), Projection.mean μ K S x u ∂table μ hL) =
      ∫ X, u X * Lift.record K S (z t) X ∂μ.toMeasure := by
    rw [setIntegral_congr_fun (measurable_record _ _)
      (show Set.EqOn (fun x => Projection.mean μ K S x u) (fun _ => Projection.mean μ K S (z t) u)
        (Report.record S (z t)) from fun x hx => reads_mean μ K S u x (z t) hx),
      setIntegral_const,smul_eq_mul,table_record,Projection.mean,
      mul_div_cancel₀ _ (Projection.mass_pos hL μ S (z t)).ne']
  rw [integral_mul_const]
  exact congrArg (· * f (z t)) he.symm

variable [TopologicalSpace A] [DiscreteTopology A] [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {Q : Site → (Site → A) → Law A} {a : A}

theorem Lawful.exterior_integral (h : Lawful m Q a) (ho : Disjoint O S)
    (hf : Continuous f) (hg : Reads O g) :
    (∫ x, f x * g x ∂m) = ∫ x, resample Q a S f x * g x ∂m := by
  rw [integral_record_expand a hg (integrable_reading m hf),integral_record_expand a hg
    (integrable_reading m (resample_continuous h.continuous a S hf))]
  refine Finset.sum_congr rfl fun z _ => congrArg (· * g (Update.fill O a z)) ?_
  exact (div_left_inj₀ (record_pos m O (Update.fill O a z)).ne').mp
    (h.pairing S O ho (Update.fill O a z) f hf).symm

end UniqueCFT.Report.Null
end
