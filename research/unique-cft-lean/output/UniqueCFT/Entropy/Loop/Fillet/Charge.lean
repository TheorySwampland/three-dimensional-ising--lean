module

public import UniqueCFT.Entropy.Loop.Force
public import UniqueCFT.Entropy.SweepResult
import Mathlib.Tactic.Linarith

/-! The horizontal force of one isolated shoulder controls the total
absolute pressure on the corresponding part of a joint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Real TwoSided Filter

def UnitForce (S : Finset Site → ℝ) (η : ℝ) : Prop :=
  ∀ s, 0 < s → ∀ β ∈ Ioc 0 η,
    IntegrableOn (fun y => pressure S (left s β) (-point s β y)) (Ioi 0) ∧
    (∫ y in Ioi 0, pressure S (left s β) (-point s β y)) =
      stripCeiling S / 2 * (1-cos β) ∧
    ∀ y ∈ Ioi (0:ℝ), 0 ≤ pressure S (left s β) (-point s β y)

variable {S : Finset Site → ℝ} {s u β η M : ℝ}

theorem UnitForce.joint (hi : UnitForce S η) (h : StripEntropy S M)
    (hg : Balance S η) (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) :
    IntegrableOn (fun y => pressure S (Shoulder.joint s β u β) (-point s β y)) (Ioi 0) ∧
    (∫ y in Ioi 0, pressure S (Shoulder.joint s β u β) (-point s β y)) =
      stripCeiling S / 2 * (1-cos β) - force S s u β ∧
    (∫ y in Ioi 0, |pressure S (Shoulder.joint s β u β) (-point s β y)|) ≤
      stripCeiling S / 2 * (1-cos β) + force S s u β := by
  obtain ⟨hi',he,hn⟩ := hi s hs β hb
  have hf := hg.integrable_left h.submod h.site hs hu hb hb
  let f (y : ℝ) := pressure S (left s β) (-point s β y)
  let j (y : ℝ) := pressure S (Shoulder.joint s β u β) (-point s β y)
  have hj : j = f - fromLeft S s β u β := by
    funext y
    simp only [j,f,Pi.sub_apply,fromLeft,sub_sub_cancel]
  have hx : IntegrableOn j (Ioi 0) := hj.symm ▸ hi'.sub hf
  refine ⟨hx,?_,?_⟩
  · change (∫ y in Ioi 0, j y) = _
    rw [hj]
    simp only [Pi.sub_apply,f,integral_sub hi' hf,he]
    rfl
  change (∫ y in Ioi 0, |j y|) ≤ _
  rw [←he,force,mixed,←integral_add hi' hf]
  apply integral_mono_ae hx.abs (hi'.add hf)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [hj,Pi.sub_apply]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (show 0 ≤ f y from hn y hy),
    abs_of_nonneg (fromLeft_nonneg h.submod h.site _ _ _ _ _)]; rfl)

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
