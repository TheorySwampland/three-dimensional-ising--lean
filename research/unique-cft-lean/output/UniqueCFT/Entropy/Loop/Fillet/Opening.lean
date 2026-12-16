module

public import UniqueCFT.Entropy.Loop.Fillet.Work
public import UniqueCFT.Entropy.Loop.Fillet.Track
public import UniqueCFT.Entropy.Loop.Fillet.Flux
public import UniqueCFT.Entropy.Loop.Fillet.Radius
import Mathlib.Tactic.Linarith

/-! The angular and radial work on the same joint. The outer
plateau has identical price parameters for both traversals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Real TwoSided

def angleWork (S : Finset Site → ℝ) (s u β : ℝ) :=
  work S (fun t => height s u t) (fun t => velB s u t) 0 β

def radiusRate (S : Finset Site → ℝ) (u β s : ℝ) :=
  radiusWork s β (fun y => pressure S (joint s β u β) (-point s β y))

variable {S : Finset Site → ℝ} {s u v β R M η C : ℝ}
    (h : StripEntropy S M) (hi : UnitForce S η)
    (hg : Balance S η) (hf : ForceControl (force S) η C)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hη : η ≤ 1/2)

include h hi hg hf hs hu hb hη

theorem angle_expense (hE : ExteriorDecay S) (hR : s+u ≤ R) :
    Expense S R 0 (depth s u β) {z : ℂ | z.im < 0} (shape s u β) (angleWork S s u β) := by
  have h₀ : under (fun t => height s u t) 0 = {z : ℂ | z.im < 0} := by
    ext z
    simp only [under,mem_ofPred,height_zero]
  rw [←h₀]
  have ha : β ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1,hb.2.trans hη⟩
  exact (plateau_b hs hu ha hR).expense h.submod h.translate h.site hE ((add_pos hs hu).trans_le hR)
    (measurable_velB measurable_const measurable_const measurable_fst measurable_snd)
    (fun _ ht => height_deriv_b hs hu ⟨ht.1,ht.2.le.trans ha.2⟩)
    ⟨s+u,fun _ ht => velB_bounds hs hu ⟨ht.1.le,ht.2.le.trans ha.2⟩⟩
    (flux_integrable_b h hi hg hf hs hu hb hη)

theorem radial_expense (hE : ExteriorDecay S) (hv : s ≤ v) (hR : v+u ≤ R) :
    IntegrableOn (radiusRate S u β) (Ioc s v) ∧
    Expense S R (depth s u β) (depth v u β) (shape s u β) (shape v u β)
      (∫ t in Ioc s v, radiusRate S u β t) := by
  have ha : β ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1,hb.2.trans hη⟩
  let f (t : ℝ) := height t u β
  let V (t : ℝ) := velS t u β
  have hp : ∀ᵐ t ∂volume.restrict (Ioc s v),
      (∫ x in Iio 0, flux S f V t x) = radiusRate S u β t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (integral_velS S (hs.trans ht.1) hu ha (hi.joint h hg (hs.trans ht.1) hu hb).1).2
  have hu' := flux_integrable_s h hi hg hf hs hu hb hη hv
  refine ⟨hu'.integral_prod_left.congr hp,?_⟩
  rw [←integral_congr_ae hp]
  exact (plateau_s hs hu ha hv hR).expense h.submod h.translate h.site hE
    ((add_pos (hs.trans_le hv) hu).trans_le hR)
    (measurable_velS measurable_fst measurable_const measurable_const measurable_snd)
    (fun _ ht => height_deriv_s (hs.trans ht.1) hu ha)
    ⟨1,fun _ _ => velS_bounds (Ioc_subset_Icc_self ha) _ _⟩ hu'

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
