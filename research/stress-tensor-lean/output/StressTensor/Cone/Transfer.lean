module

public import StressTensor.Cone.Character
public import StressTensor.Cone.Source
import Mathlib.Tactic.Ring

/-! A bounded positive multiplier in the annulus may be attached to
either record. Seen from the smaller sphere it is an exterior weight.
Seen from the unit sphere it is an interior observable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer UniqueCFT.Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {r : Realization ν p b μ} {x y z : Ambient μ} {W J : TemperedField → ℝ}

theorem product_local {U : Set (Point 2)} (hx : x ∈ localSpace μ U)
    (hw : AEStronglyMeasurable[localField U] W μ.toMeasure)
    (hz : z =ᵐ[μ.toMeasure] (fun ω => x ω * W ω)) : z ∈ localSpace μ U :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    (((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mul hw).congr hz.symm)

theorem Positive.insert (hx : Positive r Δ x) (hs : IsScaleCovariant μ Δ) (ht : 0 ≤ t)
    (hw : Mask r Δ W) (ho : AEStronglyMeasurable[localField (outside (exp (-t)))] W μ.toMeasure)
    (hz : z =ᵐ[μ.toMeasure] (fun ω => move hs t x ω * W ω)) : Positive r Δ z := by
  intro y hy hp
  let q : Ambient μ := (hw.product y).toLp _
  have hq : q =ᵐ[μ.toMeasure] (fun ω => y ω * W ω) := (hw.product y).coeFn_toLp
  have hq' : q ∈ localSpace μ (outside (exp (-t))) := by
    have he : outside 1 ⊆ outside (exp (-t)) :=
      fun _ h => lt_of_le_of_lt (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) h
    exact product_local (localSpace_mono μ he hy) ho hq
  have hmove := move_outside hs hq' (-t)
  rw [neg_neg,← Real.exp_add,add_neg_cancel,Real.exp_zero] at hmove
  have h := hx _ hmove ((hp.mul hw hq).change hs (.scale (-t)) (move_ae hs (-t) q))
  rw [← move_inner] at h
  refine h.trans_eq ?_
  rw [← UniqueCFT.Signed.integral_product,← UniqueCFT.Signed.integral_product]
  refine integral_congr_ae ?_
  filter_upwards [hz,hq] with ω he he'
  rw [he,he']
  ring

/-- Annular readings need not be bounded or nonnegative. The sign
condition applies only to the corresponding square multiplier. -/
structure Middle (r : Realization ν p b μ) (Δ t : ℝ) (J : TemperedField → ℝ) : Prop where
  stable : Stable r Δ J
  invariant : Invariant μ J
  inner : AEStronglyMeasurable[localField (inside 1)] J μ.toMeasure
  outer : AEStronglyMeasurable[localField (outside (exp (-t)))] J μ.toMeasure

theorem Middle.mul (h : Middle r Δ t J) (h' : Middle r Δ t W) :
    Middle r Δ t (fun ω => J ω * W ω) :=
  ⟨h.stable.mul h'.stable,h.invariant.mul h'.invariant,h.inner.mul h'.inner,h.outer.mul h'.outer⟩

theorem Middle.one (r : Realization ν p b μ) (Δ t : ℝ) : Middle r Δ t (fun _ => 1) :=
  ⟨fun _ _ => Observed.const r 1,⟨.of_forall fun _ => rfl,.of_forall fun _ => rfl,
    .of_forall fun _ => rfl⟩,aestronglyMeasurable_const,aestronglyMeasurable_const⟩

theorem Middle.map (h : Middle r Δ t J) {f : ℝ → ℝ} (hf : Continuous f) :
    Middle r Δ t (fun ω => f (J ω)) :=
  ⟨h.stable.map hf,h.invariant.map f,hf.comp_aestronglyMeasurable h.inner,
    hf.comp_aestronglyMeasurable h.outer⟩

theorem Middle.measurable (h : Middle r Δ t J) : AEStronglyMeasurable J μ.toMeasure :=
  h.inner.mono (localField_le _)

theorem Middle.applied (h : Middle r Δ t W) (hw : Mask r Δ W)
    (hcf : IsConformalField μ Δ) (ht : 0 ≤ t) (u : Space μ) (hu : u ∈ chamberCone hμ r Δ) :
    ∃ w ∈ chamberCone hμ r Δ, ∀ v, Lowest hμ hcf v → ⟪w,v⟫ = sandwich hcf.1 t u v W := by
  let z := (hw.product (move hcf.1 t u.val)).toLp _
  have hz : z =ᵐ[μ.toMeasure] (fun ω => move hcf.1 t u.val ω * W ω) :=
    (hw.product _).coeFn_toLp
  have hp : Positive r Δ z :=
    (show Positive r Δ u.val from hu.2).insert hcf.1 ht hw h.outer hz
  have hi : z ∈ localSpace μ (inside 1) :=
    product_local (inward hcf.1 ht u.property.1) h.inner hz
  have hc : Character hμ z := ((sector_character hu.1).inward hcf.1 t).mul h.invariant hz
  refine ⟨_,hp.shell hcf hi hc,fun v hv => ?_⟩
  rw [shell_pair _ hv.1,← UniqueCFT.Signed.integral_product,sandwich]
  apply integral_congr_ae
  filter_upwards [hz] with ω he
  rw [he,mul_assoc]

theorem Middle.clip_square (h : Middle r Δ t J) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (ht : 0 ≤ t) {M : ℝ} (hM : 0 ≤ M) :
    SupportsSquares hμ hcf (chamberCone hμ r Δ) t (fun ω => clip M (J ω)) := by
  intro u hu d
  have hh := h.map (show Continuous (fun z => (d + clip M z)^2) from
    (continuous_const.add (continuous_clip M)).pow 2)
  refine hh.applied ⟨hh.measurable,⟨(|d|+M)^2,sq_nonneg _,?_⟩,hh.stable⟩ hcf ht u hu
  refine .of_forall fun ω => ⟨sq_nonneg _,?_⟩
  rw [← sq_abs (d + _)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
    (add_le_add le_rfl (clip_bound hM _))) _

end StressTensor.Cone
end
