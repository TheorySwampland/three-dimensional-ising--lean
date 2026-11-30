module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
public import NonzeroQFT.SelectionBump
public import NonzeroQFT.SelectionIntegral

/-! A positive off-origin value of a radial two-point density gives a positive reflected pairing. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory
open scoped Topology

/-- The covariance agrees with the two-point density on compactly supported separated tests. -/
def RepresentsSeparatedCovariance (μ : FieldLaw) (K : Point 2 → ℝ) : Prop :=
  ∀ f g : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    HasCompactSupport (g : Point 2 → ℝ) →
    Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ)) →
    let integrand := fun p : Point 2 × Point 2 => f p.1 * g p.2 * K (p.2 - p.1)
    Integrable integrand volume ∧
      (∫ ω : TemperedField, ω f * ω g ∂μ.toMeasure) = ∫ p, integrand p

private theorem continuous_timeReflection : Continuous (timeReflection 2) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0 <;> simp [timeReflection, hi] <;> fun_prop

private theorem timeReflection_involution (x : Point 2) :
    timeReflection 2 (timeReflection 2 x) = x := by
  funext i
  by_cases hi : i = 0 <;> simp [timeReflection, hi]

private def reflectionHomeomorph : Point 2 ≃ₜ Point 2 where
  toFun := timeReflection 2
  invFun := timeReflection 2
  left_inv := timeReflection_involution
  right_inv := timeReflection_involution
  continuous_toFun := continuous_timeReflection
  continuous_invFun := continuous_timeReflection

private theorem reflectTest_tsupport (f : RealTest) :
    tsupport (reflectTest f : Point 2 → ℝ) = reflectionHomeomorph ⁻¹' tsupport (f : Point 2 → ℝ) := by
  have h : (reflectTest f : Point 2 → ℝ) = (f : Point 2 → ℝ) ∘ reflectionHomeomorph :=
    funext (reflectTest_apply f)
  rw [h, tsupport_comp_eq_preimage]

/-- Reflection carries a compact positive-time support to a disjoint compact support. -/
theorem reflectTest_compactSupport_disjoint {f : RealTest}
    (hc : HasCompactSupport (f : Point 2 → ℝ))
    (ht : tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0}) :
    HasCompactSupport (reflectTest f : Point 2 → ℝ) ∧
    Disjoint (tsupport (reflectTest f : Point 2 → ℝ)) (tsupport (f : Point 2 → ℝ)) := by
  refine ⟨?_, ?_⟩
  · change IsCompact (tsupport (reflectTest f : Point 2 → ℝ))
    rw [reflectTest_tsupport]
    exact reflectionHomeomorph.isCompact_preimage.mpr hc
  · rw [reflectTest_tsupport, Set.disjoint_left]
    intro x hx hy
    have hneg := ht hx
    have hpos := ht hy
    change 0 < (timeReflection 2 x) 0 at hneg
    change 0 < x 0 at hpos
    simp [timeReflection, hpos.not_gt] at hneg

private theorem radius_pos_of_ne_zero {z : Point 2} (hz : z ≠ 0) : 0 < radius z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    contrapose! hz
    exact funext hz
  apply Real.sqrt_pos_of_pos
  apply Finset.sum_pos' (fun i _ => sq_nonneg (z i))
  exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private theorem exists_positive_time_center (K : Point 2 → ℝ)
    (hrad : ∀ x y, radius x = radius y → K x = K y)
    (hpos : ∃ z, z ≠ 0 ∧ 0 < K z) :
    ∃ c : Point 2, 0 < c 0 ∧ c - timeReflection 2 c ≠ 0 ∧
      0 < K (c - timeReflection 2 c) := by
  obtain ⟨z, hz, hK⟩ := hpos
  have hr := radius_pos_of_ne_zero hz
  let c : Point 2 := ![radius z / 2, 0, 0]
  have hc : 0 < c 0 := by simpa [c] using half_pos hr
  have hd : c - timeReflection 2 c = ![radius z, 0, 0] := by
    funext i
    fin_cases i <;> simp [c, timeReflection]
  refine ⟨c, hc, ?_, ?_⟩
  · intro h
    have h0 := congrFun (hd.symm.trans h) 0
    exact hr.ne' (by simpa using h0)
  · have hcircle : radius (c - timeReflection 2 c) = radius z := by
      rw [hd]
      simp [radius, Fin.sum_univ_succ]
    rwa [hrad _ _ hcircle]

/-- A positive off-origin value can be rotated onto the time axis. A bump centered halfway
along that axis and its reflection sample the density near the resulting separation. -/
theorem hasPositiveReflectedPairing_of_kernel {μ : FieldLaw} {K : Point 2 → ℝ}
    (hcov : RepresentsSeparatedCovariance μ K)
    (hcont : ContinuousOn K ({0}ᶜ : Set (Point 2)))
    (hrad : ∀ x y, radius x = radius y → K x = K y)
    (hpos : ∃ z, z ≠ 0 ∧ 0 < K z) : HasPositiveReflectedPairing μ := by
  obtain ⟨c, hc, hsep, hK⟩ := exists_positive_time_center K hrad hpos
  have hKcont : ContinuousAt K (c - timeReflection 2 c) :=
    hcont.continuousAt (isOpen_compl_singleton.mem_nhds hsep)
  let B := fun p : Point 2 × Point 2 => K (p.2 - timeReflection 2 p.1)
  have hBcont : ContinuousAt B (c,c) :=
    hKcont.comp_of_eq (continuous_snd.sub (continuous_timeReflection.comp continuous_fst)).continuousAt rfl
  obtain ⟨f, hcompact, htime, hnonneg, hfc, hlocal⟩ :=
    exists_positiveTime_bump_of_continuousAt hc hBcont hK
  obtain ⟨hreflect, hdisj⟩ := reflectTest_compactSupport_disjoint hcompact htime
  obtain ⟨hintegrable, heval⟩ := hcov (reflectTest f) f hreflect hcompact hdisj
  refine ⟨f, hcompact, htime, heval.trans_gt ?_⟩
  apply integral_pos_of_nonneg_of_continuousAt (c := (timeReflection 2 c, c)) _ hintegrable
  · apply ((reflectTest f).continuous.comp continuous_fst).continuousAt.mul
        (f.continuous.comp continuous_snd).continuousAt |>.mul
    exact hKcont.comp_of_eq (continuous_snd.sub continuous_fst).continuousAt rfl
  · simp only [reflectTest_apply, timeReflection_involution]
    exact mul_pos (mul_pos hfc hfc) hK
  · intro p
    rw [reflectTest_apply]
    by_cases hx : f (timeReflection 2 p.1) = 0
    · simp [hx]
    by_cases hy : f p.2 = 0
    · simp [hy]
    have hk := hlocal (timeReflection 2 p.1) p.2 hx hy
    change 0 < K (p.2 - timeReflection 2 (timeReflection 2 p.1)) at hk
    rw [timeReflection_involution] at hk
    exact mul_nonneg (mul_nonneg (hnonneg _) (hnonneg _)) hk.le

/-- In particular the selector's positive cube mass forces a positive reflected pairing.
Lebesgue measure ignores the unrestricted value of the density at the origin. -/
theorem hasPositiveReflectedPairing_of_kernelIntegral {μ : FieldLaw} {K : Point 2 → ℝ}
    (hcov : RepresentsSeparatedCovariance μ K)
    (hcont : ContinuousOn K ({0}ᶜ : Set (Point 2)))
    (hrad : ∀ x y, radius x = radius y → K x = K y)
    {Q : Set (Point 2)} (hmass : 0 < ∫ z in Q, K z) : HasPositiveReflectedPairing μ := by
  apply hasPositiveReflectedPairing_of_kernel hcov hcont hrad
  by_contra! h
  apply hmass.not_ge
  apply integral_nonpos_of_ae
  filter_upwards [Measure.ae_ne (volume.restrict Q) 0] with z hz
  exact h z hz

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
