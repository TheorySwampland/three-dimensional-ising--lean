module

public import UniqueCFT.Lattice.Report.Arc.StationaryRows
public import UniqueCFT.Lattice.Report.Arc.PosteriorResidue
public import UniqueCFT.Lattice.Report.Null.FieldTransport
public import UniqueCFT.Model.Report.Null.RealMode

/-! The real part of a stationary formal mean is the expectation
on the actual infinite table. Stationarity of this concrete measure
is read from the empty observation in the microscopic tower. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped TensorProduct Classical

variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [TopologicalSpace Y] [DiscreteTopology Y]

def lawIntegral (u : Measure (Site → Y)) [IsProbabilityMeasure u] :
    ↥(localized Y) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂u
  map_add' f g := integral_add (integrable_reading _ (localized_continuous f.property))
    (integrable_reading _ (localized_continuous g.property))
  map_smul' c f := integral_const_mul c f.val

omit [TopologicalSpace Y] [DiscreteTopology Y] [Fintype Y] [MeasurableSingletonClass Y] in
private theorem test_norm (u : Measure (Site → Y)) [IsProbabilityMeasure u]
    (f : ↥(localized Y)) : ‖∫ x, f.val x ∂u‖ ≤ gauge 0 f := by
  refine (norm_integral_le_of_norm_le (integrable_const (μ := u) (gauge 0 f))
    (.of_forall fun x => ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs]
  exact gauge_point 0 f x

theorem lawIntegral_continuous (u : Measure (Site → Y)) [IsProbabilityMeasure u] :
    let _ := localTopology Y
    Continuous (lawIntegral u) := by
  intro _
  apply WithSeminorms.continuous_of_isBounded (local_withSeminorms Y) (norm_withSeminorms ℝ ℝ)
  refine Seminorm.IsBounded.of_real fun _ => ⟨{0},1,fun f => ?_⟩
  rw [Finset.sup_singleton,one_mul]
  exact test_norm u f

theorem lawIntegral_unit (u : Measure (Site → Y)) [IsProbabilityMeasure u] :
    lawIntegral u (Arc.one Y) = 1 := by
  change (∫ _ : Site → Y, (1:ℝ) ∂u) = 1
  simp

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K) (hL : Local K R)

include hs hk hf in
theorem table_reverse_mean (f : ↥(localized P.menu.A)) :
    (∫ x, D.reverse (encoded P μ K w a) f.val x ∂table μ hL) =
      ∫ x, f.val x ∂table μ hL := by
  obtain ⟨_,_,_,_,hm,hY,hy⟩ := hs.successor hk hf
  have h := hm.reverse_word hY hL hy (hm.tendsto_radial w a)
    (localized_continuous f.property) ∅ (fun _ => a)
  have he : Report.record ∅ (fun _ : Site => a) = Set.univ := by
    ext x
    simp [Report.record]
  simpa only [he,Measure.restrict_univ,Lift.factor,Finset.prod_empty,one_mul] using h

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {φ ψ : P.menu.A → P.menu.A} {ℓ : Arc.Local A P.menu.A →ₗ[A] A}

include hs hk hf in
theorem mean_residue (hq : Resampling.realPart B q = encoded P μ K w a)
    (ht : T.Matches D q) (ho : Odd n) (hv : Arc.Posterior.Solved w a q T)
    (hu : Arc.UniqueStationary (Arc.Posterior.reverse w a q T))
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) φ ψ ℓ)
    (F : Arc.Local A P.menu.A) :
    B.residue (ℓ F) = ∫ x, (coefficient B.residue.toLinearMap F).val x ∂table μ hL := by
  let U := lawIntegral (table μ hL)
  let l := B.residue.toLinearMap
  let M := l.comp (ℓ.restrictScalars ℝ) - U.comp (coefficient l)
  have he (X) : M X = B.residue (ℓ X) - U (coefficient l X) := rfl
  have hm : Arc.ScalarContinuous M := by
    let _ := localTopology P.menu.A
    intro c
    simp only [he,coefficient_tmul,map_smul]
    have hu' : Continuous U := lawIntegral_continuous (table μ hL)
    exact (hℓ.continuous c l).sub (hu'.const_smul (l c))
  have hi : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hr (X) : M (Arc.Posterior.reverse w a q T X) = M X := by
    rw [he,he,hℓ.invariant]
    apply congrArg (_ - ·)
    change (∫ x, (coefficient B.residue.toLinearMap (Arc.Posterior.reverse w a q T X)).val x
      ∂table μ hL) = ∫ x, (coefficient B.residue.toLinearMap X).val x ∂table μ hL
    rw [hv.reverse_residue D hi ht ho,hq]
    exact table_reverse_mean hs hk hf hL (coefficient l X)
  have hz (c : A) : M (c ⊗ₜ[ℝ] Arc.one P.menu.A) = 0 := by
    have he' : ℓ (c ⊗ₜ[ℝ] Arc.one P.menu.A) = c := by
      rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,
        show ℓ (1 ⊗ₜ[ℝ] Arc.one P.menu.A) = 1 from hℓ.unit,smul_eq_mul,mul_one]
    rw [he,he',coefficient_tmul,map_smul,show U (Arc.one _) = 1 from lawIntegral_unit _,
      smul_eq_mul,mul_one]
    exact sub_self _
  exact sub_eq_zero.mp (LinearMap.congr_fun (hu M hm hr hz) F)

end UniqueCFT.Report.Null
end
