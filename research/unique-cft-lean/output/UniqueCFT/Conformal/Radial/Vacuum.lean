module

public import UniqueCFT.Conformal.Radial.Mode
public import UniqueCFT.Conformal.Radial.Bound
import Mathlib.Tactic.Ring

/-! Positive radial separation gives a strictly positive lower comparison
for pairs of events. A vector measured on both sides of a nonempty
annular gap must therefore be constant. Equality in the radial contraction
places every fixed vector in such a pair of records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter Set QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t r R : ℝ} {hs : IsScaleCovariant μ Δ}

private theorem same_of_le {f g : TemperedField → ℝ} (hf : Integrable f μ.toMeasure)
    (hg : Integrable g μ.toMeasure) (hle : f ≤ᵐ[μ.toMeasure] g)
    (he : ∫ ω, f ω ∂μ.toMeasure = ∫ ω, g ω ∂μ.toMeasure) :
    f =ᵐ[μ.toMeasure] g := by
  have h : 0 ≤ᵐ[μ.toMeasure] (g - f) := by
    filter_upwards [hle] with ω hω
    exact sub_nonneg.mpr hω
  have hz := (integral_eq_zero_iff_of_nonneg_ae h (hg.sub hf)).mp (by
    rw [integral_sub' hg hf,he,sub_self])
  filter_upwards [hz] with ω hω
  exact (sub_eq_zero.mp hω).symm

theorem common_constant (hμ : IsSubsequentialScalingLimit ν p a μ) (hr : r < R)
    {x : Ambient μ} (hx : x ∈ localSpace μ (inside r)) (hy : x ∈ localSpace μ (outside R)) :
    x =ᵐ[μ.toMeasure] (fun _ => ∫ ω, x ω ∂μ.toMeasure) := by
  let ρ := μ.toMeasure
  let m := ∫ ω, x ω ∂ρ
  have hi : AEStronglyMeasurable[localField (inside r)] x ρ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have ho : AEStronglyMeasurable[localField (outside R)] x ρ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hy
  let A := {ω | hi.mk x ω < m}
  let B := {ω | m < ho.mk x ω}
  have ha : MeasurableSet[localField (inside r)] A :=
    measurableSet_lt hi.stronglyMeasurable_mk.measurable measurable_const
  have hb : MeasurableSet[localField (outside R)] B :=
    measurableSet_lt measurable_const ho.stronglyMeasurable_mk.measurable
  have hn : ρ (A ∩ B) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hi.ae_eq_mk,ho.ae_eq_mk] with ω hu hv
    exact fun h => (show hi.mk x ω < m from h.1).not_ge
      ((show m < ho.mk x ω from h.2).le.trans_eq (hv.symm.trans hu))
  obtain ⟨C,_,hc⟩ := separated_pair hμ hr
  have hz : ρ.real A * ρ.real B = 0 := by
    apply le_antisymm _ (mul_nonneg measureReal_nonneg measureReal_nonneg)
    have he : ρ.real (A ∩ B) = 0 := (measureReal_eq_zero_iff (by finiteness)).mpr hn
    exact (hc _ _ ha hb).1.trans_eq (by rw [he,mul_zero])
  have hf : Integrable x ρ := (Lp.memLp x).integrable (by norm_num)
  have hm : ∫ _ω, m ∂ρ = ∫ ω, x ω ∂ρ := by simp [m]
  rcases mul_eq_zero.mp hz with h|h
  · have hA : ∀ᵐ ω ∂ρ, ω ∉ A :=
      measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff (by finiteness)).mp h)
    refine (same_of_le (μ := μ) (integrable_const m) hf ?_ hm).symm
    filter_upwards [hA,hi.ae_eq_mk] with ω hω he
    exact (not_lt.mp (show ¬ hi.mk x ω < m from hω)).trans_eq he.symm
  · have hB : ∀ᵐ ω ∂ρ, ω ∉ B :=
      measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff (by finiteness)).mp h)
    refine same_of_le (μ := μ) hf (integrable_const m) ?_ hm.symm
    filter_upwards [hB,ho.ae_eq_mk] with ω hω he
    exact he.trans_le (not_lt.mp (show ¬ m < ho.mk x ω from hω))

theorem move_fixed {x : Space μ} (hx : S hs t x = x) : move hs t x.val = x.val := by
  have hi : ⟪move hs t x.val,x.val⟫ = ‖x.val‖^2 := by
    rw [← S_inner hs,hx,real_inner_self_eq_norm_sq]
    rfl
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,(move hs t).norm_map,hi]
  ring

theorem fixed_constant (hμ : IsSubsequentialScalingLimit ν p a μ) (ht : 0 < t)
    {x : Space μ} (hx : S hs t x = x) :
    x.val =ᵐ[μ.toMeasure] (fun _ => ∫ ω, x.val ω ∂μ.toMeasure) := by
  have hi := move_inside hs (below_inside μ x.property) t
  rw [mul_one,move_fixed hx] at hi
  exact common_constant hμ (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
    hi (below_outside μ x.property)

theorem Mode.constant (hμ : IsSubsequentialScalingLimit ν p a μ)
    {x : Space μ} (hx : Mode hs 0 x) :
    x.val =ᵐ[μ.toMeasure] (fun _ => ∫ ω, x.val ω ∂μ.toMeasure) :=
  fixed_constant hμ one_pos (hs := hs) (by simpa using hx 1 zero_le_one)

end UniqueCFT.Radial
end
