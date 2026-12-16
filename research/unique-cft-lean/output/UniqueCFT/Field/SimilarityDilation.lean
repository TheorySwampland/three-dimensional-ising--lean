module

public import UniqueCFT.Field.Scale
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Dilations of a random field and of its smooth separated densities.
The lattice model is immaterial to this change of variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {K : CorrelationKernel} {Δ r : ℝ} {n : ℕ}

/-- The joint configuration space has dimension 3n. This cancels the
volume power in the smeared field scaling law. -/
theorem dilation_weight (hr : 0 < r) (Δ : ℝ) (n : ℕ) :
    ((r ^ (Δ - 3)) ^ n)⁻¹ =
      r ^ (-(n : ℝ) * Δ) * r ^ Module.finrank ℝ (Config 2 n) := by
  have hd : Module.finrank ℝ (Config 2 n) = n * 3 := by
    simp [Config, Point, Module.finrank_pi_fintype]
  rw [hd, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_natCast r (n * 3), ← Real.rpow_add hr]
  push_cast
  congr 1
  ring

private def dilateJoint (n : ℕ) (r : ℝ) (hr : 0 < r) :
    Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Config 2 n ≃L[ℝ] Config 2 n)

private theorem represents_dilate (hs : IsScaleCovariant μ Δ) (hr : 0 < r)
    {M : MomentDistribution} (hM : RepresentsFieldMoments μ M) :
    RepresentsFieldMoments μ (fun n =>
      (((r ^ (Δ - 3)) ^ n : ℝ) : ℂ)⁻¹ • (M n).comp (dilateJoint n r hr)) := by
  intro n f
  obtain ⟨hi, t, ht, _⟩ := hM n f
  obtain ⟨_, g, hg, he⟩ := hM n (fun i => dilateTest r hr (f i))
  have htg : dilateJoint n r hr t = g := by
    ext x
    change t (r • x) = g x
    rw [ht, hg]
    rfl
  refine ⟨hi, t, ht, ?_⟩
  change (((r ^ (Δ - 3)) ^ n : ℝ) : ℂ)⁻¹ * (M n) (dilateJoint n r hr t) = _
  have ha : (((r ^ (Δ - 3)) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (Real.rpow_pos_of_pos hr _) n).ne'
  rw [htg, he, mixedMoment_dilation hs hr f, Complex.ofReal_mul, inv_mul_cancel_left₀ ha]

/-- The density for the same field after joint precomposition by a dilation.
No information about the kernel at coincident points is needed. -/
theorem represents_dilated_kernel (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r) :
    RepresentsSeparatedMoments μ (fun n x => r ^ (-(n : ℝ) * Δ) * K n (r⁻¹ • x)) := by
  obtain ⟨M, hM, hk⟩ := hK
  refine ⟨_, represents_dilate hs hr hM, fun n => ⟨?_, ?_⟩⟩
  · apply contDiffOn_const.mul
    let e : Config 2 n ≃L[ℝ] Config 2 n :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
    exact (hk n).1.comp e.contDiff.contDiffOn
      fun _ hx => (smul_right_injective (Point 2) (inv_ne_zero hr.ne')).comp hx
  intro f hf hd
  let e : Config 2 n ≃L[ℝ] Config 2 n :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have hfc : HasCompactSupport (dilateJoint n r hr f : Config 2 n → ℂ) :=
    hf.comp_homeomorph e.toHomeomorph
  have hfd : Disjoint (tsupport (dilateJoint n r hr f : Config 2 n → ℂ))
      (coincidenceLocus 2 n) := by
    change Disjoint (tsupport (f ∘ e.toHomeomorph)) _
    rw [tsupport_comp_eq_preimage, Set.disjoint_left]
    rintro x h ⟨i, j, hij, he⟩
    exact Set.disjoint_left.mp hd h ⟨i, j, hij, congrArg (fun u : Point 2 => r • u) he⟩
  obtain ⟨hi, he⟩ := (hk n).2 _ hfc hfd
  let g : Config 2 n → ℂ := fun y => (K n y : ℂ) * f (r • y)
  change M n (dilateJoint n r hr f) = ∫ y, g y at he
  change Integrable g volume at hi
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hid (x : Config 2 n) : ((r ^ (-(n : ℝ) * Δ) * K n (r⁻¹ • x) : ℝ) : ℂ) * f x =
      ((r ^ (-(n : ℝ) * Δ) : ℝ) : ℂ) * g (r⁻¹ • x) := by
    rw [Complex.ofReal_mul, mul_assoc]
    simp only [g, smul_inv_smul₀ hr.ne']
  dsimp only
  simp_rw [hid]
  refine ⟨(hi.comp_smul (inv_ne_zero hr.ne')).const_mul _, ?_⟩
  rw [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, he,
    integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g hr.le,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    dilation_weight hr Δ n]

/-- Homogeneity holds pointwise on the entire locus of distinct configurations. -/
theorem kernel_dilate (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hr : 0 < r) {x : Config 2 n} (hx : Function.Injective x) :
    K n (r • x) = r ^ (-(n : ℝ) * Δ) * K n x := by
  have hx' : Function.Injective (r • x) := (smul_right_injective (Point 2) hr.ne').comp hx
  have h := (hK.eq_on_distinct (represents_dilated_kernel hs hK hr) hx').symm
  simpa only [inv_smul_smul₀ hr.ne'] using h

end UniqueCFT
end
