module

public import UniqueCFT.Conformal.Radial.BallMarkov
import UniqueCFT.Entropy.Kosaki.GermWitness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Linarith

/-! The centered error of a local insertion pairs to zero against
every exterior reading. The projection admits the same uniform bound
as the original insertion, even though its defining record is an
intersection of two completed subspaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Coupling QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r B : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (c : Point 2) {u v : Ambient μ}

include hμ hcf in
theorem sphere_orthogonal (hr : 0 < r) (hu : u ∈ localSpace μ (insideAt c r))
    (hv : v ∈ localSpace μ (outsideAt c r)) :
    ⟪u - (sphereAt μ c r).starProjection u,v⟫ = 0 := by
  rw [inner_sub_left,separation_at hμ hcf c hr u hu v hv,
    ← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr
      ((sphereAt μ c r).starProjection_apply_mem _),sub_self]

include hμ hcf in
theorem sphere_test (hr : 0 < r) (hu : u ∈ localSpace μ (insideAt c r))
    (F : TemperedField → ℝ) (hf : Measurable[localField (outsideAt c r)] F)
    (hb : ∀ X, |F X| ≤ 1) :
    (∫ X, (u - (sphereAt μ c r).starProjection u) X * F X ∂μ.toMeasure) = 0 := by
  obtain ⟨v,hv,_,he⟩ := Entropy.Kosaki.bounded_lpMeas (μ := μ.toMeasure)
    (localField_le _) zero_le_one hf hb
  rw [← sphere_orthogonal hμ hcf c hr hu (v := v) hv,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with X hX
  rw [Real.inner_apply,hX]

include hμ hcf in
theorem sphere_condExp (hr : 0 < r) (hu : u ∈ localSpace μ (insideAt c r)) :
    (sphereAt μ c r).starProjection u =ᵐ[μ.toMeasure]
      μ.toMeasure[u | localField (outsideAt c r)] := by
  have hm := localField_le (outsideAt c r)
  have he : (sphereAt μ c r).starProjection u =
      (condExpL2 ℝ ℝ (μ := μ.toMeasure) hm u).val := by
    let v := (sphereAt μ c r).starProjection u
    let z := (condExpL2 ℝ ℝ (μ := μ.toMeasure) hm u).val
    have hv : v ∈ localSpace μ (outsideAt c r) :=
      sphereAt_outside _ _ _ ((sphereAt μ c r).starProjection_apply_mem _)
    have hz : z ∈ localSpace μ (outsideAt c r) :=
      (condExpL2 ℝ ℝ (μ := μ.toMeasure) hm u).property
    have hw := (localSpace μ (outsideAt c r)).sub_mem hv hz
    have h₁ : ⟪u-v,v-z⟫ = 0 := sphere_orthogonal hμ hcf c hr hu hw
    have h₂ : ⟪z,v-z⟫ = ⟪u,v-z⟫ := inner_condExpL2_eq_inner_fun hm u (v-z)
      (mem_lpMeas_iff_aestronglyMeasurable.mp hw)
    rw [inner_sub_left,sub_eq_zero] at h₁
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (show ⟪v-z,v-z⟫ = 0 by rw [inner_sub_left,h₂,h₁,sub_self]))
  have ht := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at ht
  rw [he]
  exact ht

private theorem clip_contract {x y B : ℝ} (hx : |x| ≤ B) :
    |x - min B (max (-B) y)| ≤ |x-y| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases le_total (-B) y with h|h
  · rw [max_eq_right h]
    rcases le_total B y with h'|h'
    · rw [min_eq_left h',abs_of_nonpos (sub_nonpos.mpr hu),
        abs_of_nonpos (sub_nonpos.mpr (hu.trans h'))]
      linarith
    · rw [min_eq_right h']
  · rw [max_eq_left h,min_eq_right (hl.trans hu),abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr (h.trans hl))]
    linarith

theorem sphere_projection_bound (c : Point 2) (r : ℝ) (hb : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) :
    ∀ᵐ X ∂μ.toMeasure, |((sphereAt μ c r).starProjection u) X| ≤ B := by
  obtain ⟨ω,hω⟩ := hb.exists
  have hB : 0 ≤ B := (abs_nonneg _).trans hω
  let P := sphereAt μ c r
  let v := P.starProjection u
  let f := fun t : ℝ => min B (max (-B) t)
  have hf : Continuous f := continuous_const.min (continuous_const.max continuous_id)
  have hbound (t : ℝ) : |f t| ≤ B :=
    abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have hmem : MemLp (f ∘ v) 2 μ.toMeasure := MemLp.of_bound
    (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)) B
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hbound _)
  let w := hmem.toLp _
  have hw : w ∈ P := by
    have hlocal {U : Set (Point 2)} (hv : v ∈ localSpace μ U) : w ∈ localSpace μ U :=
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((hf.comp_aestronglyMeasurable
          (mem_lpMeas_iff_aestronglyMeasurable.mp hv)).congr hmem.coeFn_toLp.symm)
    exact ⟨hlocal (P.starProjection_apply_mem u).1,hlocal (P.starProjection_apply_mem u).2⟩
  have hle : ‖u-w‖ ≤ ‖u-v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hb,hmem.coeFn_toLp,Lp.coeFn_sub u w,Lp.coeFn_sub u v] with X hX hw' h₁ h₂
    change w X = _ at hw'
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,hw',Real.norm_eq_abs,Real.norm_eq_abs]
    exact clip_contract hX
  have ho : ⟪u-v,v-w⟫ = 0 :=
    starProjection_inner_eq_zero u _ (P.sub_mem (P.starProjection_apply_mem u) hw)
  have hd := norm_add_sq_real (u-v) (v-w)
  rw [sub_add_sub_cancel,ho,mul_zero,add_zero] at hd
  have hn : ‖v-w‖ = 0 := by
    nlinarith only [hd,pow_le_pow_left₀ (norm_nonneg _) hle 2]
  have he : v = w := sub_eq_zero.mp (norm_eq_zero.mp hn)
  change ∀ᵐ X ∂μ.toMeasure, |v X| ≤ B
  rw [he]
  filter_upwards [hmem.coeFn_toLp] with X hX
  change w X = _ at hX
  rw [hX]
  exact hbound _

theorem sphere_bound (_hr : 0 < r) (_hu : u ∈ localSpace μ (insideAt c r))
    (hb : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) :
    ∀ᵐ X ∂μ.toMeasure, |((sphereAt μ c r).starProjection u) X| ≤ B :=
  sphere_projection_bound c r hb

end UniqueCFT.Radial
end
