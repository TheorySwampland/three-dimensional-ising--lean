module

public import UniqueCFT.Conformal.Pressure.Budget.LocalPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cover the central half of a square opening by a single shallow
probe. The comparison tube fits strictly inside the square. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra Set UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w : ℝ}

theorem probe_finite (K : Kinematics G) (v : Vacuum G.vacuum)
    (hi : IsolatedCost G.vacuum (planeNet G.net)) (hw : 0 < w) :
    chargeAt G.vacuum (oppositeCut G.net 0) (planeNet G.net (opening w)).commutant
      (planeNet G.net (probe (8*w))) ≠ ⊤ := by
  let x := -(3*w/4)
  have hm := chargeAt_conjugate (K.system.weyl.op (-x) 0) v.unit
    (planeNet K.system.net (above 0)).commutant
    (planeNet K.system.net (opening w)).commutant (planeNet K.system.net (probe (8*w)))
  have hfix : K.system.weyl.op (-x) 0 G.vacuum = G.vacuum := K.vacuum_weyl _ _
  have ha : (fun z => z + (x:ℂ)) ⁻¹' above 0 = above 0 := by ext z; simp [above]
  rw [hfix,← conjugate_commutant,← conjugate_commutant,Capped.plane_move _ _ (open_above _),
    ha,Capped.plane_move _ _ (opening_open _),Capped.plane_move _ _ (probe_open _)] at hm
  rw [base_below,← Notch.half_dual K]
  refine ne_top_of_le_ne_top ?_ hm.symm.le
  apply hi.compare v.unit (planeNet_monotone _) (by positivity : 0 < w/4)
    (by linarith : 2*(w/4) < 3*w/2) (by positivity : 0 < w/32)
    (by linarith : w/32 < w/16) (by linarith : w/16 < w/8)
    (by linarith only [sq_pos_of_pos hw])
  · intro r hr z hz
    have hv : capWidth (2*r) z.im ≤ r :=
      Real.sqrt_le_iff.mpr ⟨by linarith [hr.1],by linarith only [sq_nonneg (z.im-r)]⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
    simp only [mem_preimage,opening,rectangle,mem_ofPred_eq,mem_Ioo,x,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    exact ⟨⟨by linarith [hr.2],by linarith [hr.2]⟩,h₁,by linarith [hr.2]⟩
  · intro z hz
    simp only [mem_preimage,probe,rectangle,mem_ofPred_eq,mem_Ioo,x,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at hz
    exact ⟨by linarith only [hz.1.1],by linarith only [hz.1.2],hz.2.1,
      by linarith only [hz.2.2]⟩

end UniqueCFT.Entropy.Pressure.Budget
end
