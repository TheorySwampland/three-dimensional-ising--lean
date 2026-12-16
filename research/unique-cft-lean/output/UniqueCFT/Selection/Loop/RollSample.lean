module

public import UniqueCFT.Selection.Loop.RollIntegral
public import UniqueCFT.Entropy.Roll.LinearTrail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Support facts for the common physical law. In active-radius
coordinates the duration is bounded by twice the physical length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Set Metric Real MeasureTheory Geometry.Roll Entropy Entropy.Sweep

def OnArc (a : RollPoint) := (a.1.1 ∈ Icc (-1:ℝ) 1 ∧ a.1.2 ∈ phases) ∧ a.2 ∈ contacts

def rollRadius (a : RollPoint) := (a.2.1-a.2.2)/2

def distanceRatio (a : RollPoint) := (a.2.2+rollRadius a)/rollRadius a

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]
  {Q : AngularProbe P Ω} {a : RollPoint} {h C : ℝ}

def runLength (Q : AngularProbe P Ω) (h : ℝ) (a : RollPoint) :=
  h*Q.weight a.2/rollRadius a

theorem ae_onArc (Q : AngularProbe P Ω) : ∀ᵐ a ∂Q.rollLaw, OnArc a := Q.rollLaw_ae

namespace OnArc

variable (ha : OnArc a)
include ha

theorem phase : a.1.2 ∈ Ioc 0 (2*π/3) := by
  have ht : 3*(π/8) < a.1.2 ∧ a.1.2 ≤ 4*(π/8) := ha.1.2
  exact ⟨by linarith only [ht.1,pi_pos],by linarith only [ht.2,pi_pos]⟩

theorem radius : rollRadius a ∈ Icc (1/2) 2 := by
  have hn : rollRadius a ∈ Icc (7/8) (9/8) := (contacts_radii ha.2).2
  exact ⟨by linarith only [hn.1],by linarith only [hn.2]⟩

theorem pos : 0 < rollRadius a := by linarith only [ha.radius.1]

theorem ratio : distanceRatio a ∈ Icc (3/2) 3 :=
  Roll.orbit_ratio (contacts_radii ha.2).1 (contacts_radii ha.2).2

theorem length (hQ : Q.Centered) (hB : ∀ z, Q.weight z ≤ C) (hh : 0 ≤ h) :
    runLength Q h a ∈ Icc 0 (2*(h*C)) := by
  have hn := mul_nonneg hh (hQ.weight_nonneg a.2)
  have hu := mul_le_mul_of_nonneg_left (hB a.2) hh
  refine ⟨div_nonneg hn ha.pos.le,(div_le_iff₀ ha.pos).mpr ?_⟩
  linarith only [hu,mul_le_mul_of_nonneg_left ha.radius.1 (hn.trans hu)]

end OnArc

theorem runLength_mul (Q : AngularProbe P Ω) (h u : ℝ) (a : RollPoint) :
    runLength Q (u*h) a = u*runLength Q h a := by
  unfold runLength
  ring

theorem empty_front (d k : ℝ) : front d k 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro z ⟨⟨s,hs,hz⟩,ho⟩
  have he : s = 0 := le_antisymm hs.2 hs.1
  subst s
  simp only [zero_div,neg_zero,center_zero,mul_zero,add_zero] at hz
  exact ho (mem_closedBall.mpr hz.le)

theorem empty_reading (S : Finset Site → ℝ) (N : ℝ) (B V : Set ℂ) :
    Curve.reading S N B ∅ V = 0 := by
  simp only [Curve.reading,Geometry.conditional,magnify,image_empty,union_empty]
  ring

end UniqueCFT.Selection.Loop
end
