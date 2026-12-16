module

public import UniqueCFT.Conformal.ObservationBoundSignalCentered
import Mathlib.Tactic.Linarith

/-! Common tools for the site vectors of a windowed report. The active
sites are read from the actual window. A further mask only decreases each
dose and preserves disjoint supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Sampling Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped RealInnerProductSpace

variable {S : Finset Site} {W : Set Space}
  {V : Submodule ℝ (Lp ℝ 2 (volume.restrict W))}
  {u : ↥S → V} {F : Space → Site} {A : Space → ℝ}

/-- Each site reads its own fiber of F, with a common weight A. -/
def OnFibers (F : Space → Site) (A : Space → ℝ) (u : ↥S → V) : Prop :=
  ∀ i, ⇑(u i).val =ᵐ[volume.restrict W]
    fun x => A x * (if F x = i.val then 1 else 0)

namespace OnFibers

theorem orthogonal (hu : OnFibers F A u) : Signal.Orthogonal u := by
  intro i j hij
  change ⟪(u i).val, (u j).val⟫ = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu i, hu j] with x hi hj
  rw [Real.inner_apply, hi, hj]
  by_cases h : F x = i.val
  · have h' : F x ≠ j.val := fun he => hij (Subtype.ext (h.symm.trans he))
    simp [h']
  · simp [h]

theorem mask (hu : OnFibers F A u) {D : Set Space} (hm : StableMask V D) :
    OnFibers F (D.indicator A) (hm.signal u) := by
  intro i
  rw [hm.signal_coe]
  filter_upwards [maskProjection_apply hm.measurable (u i).val, hu i] with x hx hi
  by_cases h : x ∈ D <;> simp [hx, h, hi]

theorem active (hu : OnFibers F A u) (hW : MeasurableSet W) {i : ↥S}
    (hi : u i ≠ 0) : ∃ x ∈ W, F x = i.val := by
  by_contra! hn
  apply hi
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hu i, ae_restrict_mem hW, Lp.coeFn_zero ℝ 2 (volume.restrict W)] with x hx hw hz
  rw [hx, ite_eq_right (hn x hw), mul_zero]
  exact hz.symm

theorem norm_sq (hu : OnFibers F A u) (i : ↥S) :
    ‖u i‖ ^ 2 = ∫ x in W, (A x * (if F x = i.val then 1 else 0)) ^ 2 := by
  change ‖(u i).val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu i] with x hx
  rw [Real.inner_apply, hx, sq]

theorem bounded_mask (hu : OnFibers F A u) {ν : CriticalState} {R L d : ℝ}
    (hb : BoundedReadout ν R L d u) {D : Set Space} (hm : StableMask V D) :
    BoundedReadout ν R L d (hm.signal u) := by
  have hne (i : ↥S) (hi : hm.signal u i ≠ 0) : u i ≠ 0 := by
    intro hz
    have h := hm.norm_signal_sq_le u i
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).not_ge h
  exact ⟨(hu.mask hm).orthogonal, fun i j hi hj => hb.diameter i j (hne i hi) (hne j hj),
    fun i => (hm.norm_signal_sq_le u i).trans (hb.dose i)⟩

/-- An independently realized restriction can be compared to a global
profile without identifying their two Euclidean report spaces. -/
theorem bounded_of_restrict (hu : OnFibers F A u)
    {V' : Submodule ℝ ProfileSpace} {u' : ↥S → V'} {ν : CriticalState} {R L d : ℝ}
    (hb : BoundedReadout ν R L d u') (he : ∀ i, ⇑(u i).val =ᵐ[volume.restrict W] ⇑(u' i).val) :
    BoundedReadout ν R L d u := by
  have hle (i : ↥S) : ‖u i‖ ^ 2 ≤ ‖u' i‖ ^ 2 := by
    change ‖(u i).val‖ ^ 2 ≤ ‖(u' i).val‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, ← sq]
    refine le_trans ?_ (setIntegral_le_integral (s := W)
      (Lp.memLp (u' i).val).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _))
    exact (integral_congr_ae ((he i).mono fun _ hx => congrArg (fun z : ℝ => z ^ 2) hx)).le
  have hne (i : ↥S) (hi : u i ≠ 0) : u' i ≠ 0 := by
    intro hz
    have h := hle i
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).not_ge h
  exact ⟨hu.orthogonal, fun i j hi hj => hb.diameter i j (hne i hi) (hne j hj),
    fun i => (hle i).trans (hb.dose i)⟩

end OnFibers
end UniqueCFT.Observation.Spin
end
