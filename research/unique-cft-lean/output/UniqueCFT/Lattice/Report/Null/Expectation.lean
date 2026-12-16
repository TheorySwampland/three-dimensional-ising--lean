module

public import UniqueCFT.Lattice.Report.Null.Atom

/-! A finite posterior is tested against each atom of the reporting
table. Integrating it recovers the original magnetic expectation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D Lift
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : Finset Site} {f g : (Site → A) → ℝ} {μ : FieldLaw} {K : Kernel A} {R : ℝ}

def finiteMean (μ : FieldLaw) (K : Kernel A) (S : Finset Site)
    (F : TemperedField → ℝ) (x : Site → A) :=
  (∫ X, F X * Lift.record K S x X ∂μ.toMeasure) / Projection.mass μ K S x

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem finiteMean_reads (μ : FieldLaw) (K : Kernel A) (S : Finset Site)
    (F : TemperedField → ℝ) : Reads S (finiteMean μ K S F) := by
  intro x y h
  have he : Lift.record K S x = Lift.record K S y := by
    funext X
    exact Finset.prod_congr rfl fun i hi => by rw [h i hi]
  rw [finiteMean,finiteMean,Projection.mass,Projection.mass,he]

theorem finiteMean_atom (hL : Local K R) (F : TemperedField → ℝ) (S : Finset Site)
    (x : Site → A) :
    (∫ y in Report.record S x, finiteMean μ K S F y ∂table μ hL) =
      ∫ X, F X * Lift.record K S x X ∂μ.toMeasure := by
  rw [setIntegral_congr_fun (measurable_record _ _)
    (show Set.EqOn (finiteMean μ K S F) (fun _ => finiteMean μ K S F x)
      (Report.record S x) from fun y hy => finiteMean_reads μ K S F y x hy),
    setIntegral_const,smul_eq_mul,table_record,finiteMean,
    mul_div_cancel₀ _ (Projection.mass_pos hL μ S x).ne']

theorem finiteMean_integral (hL : Local K R) (a : A) (S : Finset Site)
    {F : TemperedField → ℝ} (ht : Integrable F μ.toMeasure) :
    (∫ x, finiteMean μ K S F x ∂table μ hL) = ∫ X, F X ∂μ.toMeasure := by
  have he := integral_record_expand a (finiteMean_reads μ K S F)
    (integrable_const (μ := table μ hL) (1:ℝ))
  simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one,table_record] at he
  rw [he]
  let G := fun z : ↥S → A => fun X => F X * Lift.record K S (Update.fill S a z) X
  have hi (z) : Integrable (G z) μ.toMeasure :=
    (Projection.bounded_record hL μ _ _).mul_integrable ht
  refine Eq.trans (b := ∑ z, ∫ X, G z X ∂μ.toMeasure) ?_ ?_
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [finiteMean,mul_div_cancel₀ _ (Projection.mass_pos hL μ S _).ne']
  rw [←integral_finsetSum _ (fun z _ => hi z)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [G,← Finset.mul_sum,← fieldLaw_mass K a,(fieldLaw K S X).total,mul_one]

theorem finite_transfer (hL : Local K R) (a : A) {u : Lp ℝ 2 μ.toMeasure}
    (hf : Integrable f (table μ hL)) (hg : Reads S g)
    (he : ∀ x, (∫ y in Report.record S x, f y ∂table μ hL) =
      ∫ X, u X * Lift.record K S x X ∂μ.toMeasure) :
    (∫ y, f y * g y ∂table μ hL) = ⟪readField μ hL a S g,u⟫ := by
  let _ : Nonempty A := ⟨a⟩
  have hi : Integrable (fun x => Projection.mean μ K S x u) (table μ hL) := by
    let _ : TopologicalSpace A := ⊥
    let _ : DiscreteTopology A := ⟨rfl⟩
    exact integrable_reading _ (reads_mean μ K S u).continuous
  rw [table_mean_pair hL a hg u,integral_record_expand a hg hf,integral_record_expand a hg hi]
  refine Finset.sum_congr rfl fun z _ => congrArg (· * g (Update.fill S a z)) ?_
  exact (he _).trans (finiteMean_atom hL u _ _).symm

end UniqueCFT.Report.Null
end
