module

public import UniqueCFT.Conformal.Pressure.Budget.LocalRoom
public import UniqueCFT.Entropy.Isolated.FixedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A short-interval price at the radius of an isolated cap suffices
for all perturbations of the marked platform. No rate at larger
interval lengths is used in the quantitative estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Isolated Set
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a s ρ w r Z : ℝ}

theorem fixed_probe (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1) (hw : 0 < w)
    (hr : r ∈ Ioo (w/32) (w/16))
    (hc : FixedBoundAt G.vacuum (planeNet G.net) Z r) :
    chargeAt G.vacuum (planeNet G.net (above 0)).commutant
      (planeNet G.net (opening (w/2))).commutant (planeNet G.net (probe w)) ≤
        ENNReal.ofReal (17*Z) := by
  let S := K.system
  let x := -(w/8)
  have hm := chargeAt_conjugate (S.weyl.op (-x) 0) hΩ
    (planeNet S.net (above 0)).commutant (planeNet S.net (opening (w/2))).commutant
    (planeNet S.net (probe w))
  have hfix : S.weyl.op (-x) 0 G.vacuum = G.vacuum := K.vacuum_weyl _ _
  have ha : (fun z => z + (x:ℂ)) ⁻¹' above 0 = above 0 := by ext z; simp [above]
  rw [hfix,← conjugate_commutant,← conjugate_commutant,Capped.plane_move _ _ (open_above _),
    ha,Capped.plane_move _ _ (opening_open _),Capped.plane_move _ _ (probe_open _)] at hm
  have h₁ : 0 < w/16 := by positivity
  have h₂ : 2*(w/16) < w/4 := by linarith only [hw]
  have h₃ : 0 < w/256 := by positivity
  have h₄ : w/256 < r := by linarith only [hw,hr.1]
  have h₅ : 2*r*(w/256) < (w/16)^2 := by nlinarith only [hr.2,hw]
  have h₆ : w/4 ≤ 8*r := by linarith only [hr.1]
  have hk := planeNet_monotone S.net
  have hi := probe_shift w
  have ho := cap_shift hw hr
  have hq := hi.trans (shallow_inside h₁ h₄)
  have he : (fun z => z + (x:ℂ)) ⁻¹' probe w ⊆ above 0 := fun _ hz => (hi hz).2.2.1
  refine hm.symm.le.trans ?_
  exact (chargeAt_le_of_interval hΩ le_rfl (anti (hk ho)) (anti (hk he)) (anti (hk hq))).trans
    ((chargeAt_mono _ _ _ (hk hi)).trans (hc h₁ h₂ h₃ h₄ h₅ h₆))

structure FixedCheap (G : Ground H) (ρ r Z : ℝ) : Prop where
  positive : 0 < ρ
  radius : r ∈ Ioo (W ρ/32) (W ρ/16)
  isolated : FixedBoundAt G.vacuum (planeNet G.net) Z r
  nonneg : 0 ≤ Z

variable [TopologicalSpace.SeparableSpace H]

def FixedCheap.plate (h : FixedCheap G ρ r Z) (K : Kinematics G) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (hc : IsolatedCost G.vacuum (planeNet G.net)) :
    Plate G ρ (weight * (17*Z)) where
  radius := W ρ/256
  positive := div_pos (W_pos h.positive) (by norm_num)
  d := finite_budget K v hl hh hc (W_pos h.positive)
  price := by
    have hw := W_pos h.positive
    have hb := (price_to_probe K v hl hh hw (hat_direction hw _) (hat_support _)
      (hat_size hw)).trans (fixed_probe K v.unit hw h.radius h.isolated)
    have hz := mul_nonneg (by norm_num : (0:ℝ) ≤ 17) h.nonneg
    have hfee := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal hz)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfee zero_le_two)
      (show 0 ≤ (W ρ/256)*(W ρ/1024) by positivity)).trans_eq ?_
    rw [weight,W_mul ρ]
    ring

theorem Comparison.fixed_rate (h : Comparison G a) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (hc : IsolatedCost G.vacuum (planeNet G.net))
    (ht : ∀ L, RailTests G.net a L) (hz : FixedCheap G ρ r Z) :
    Rate G a ρ s ((weight * (17*Z)) / (s*ρ)) :=
  (hz.plate K v hl hh hc).rate D v
    (mul_nonneg weight_pos.le (mul_nonneg (by norm_num) hz.nonneg)) ht
    (fun p => h.compares _ rfl rfl rfl p)

end UniqueCFT.Entropy.Pressure.Budget
end
