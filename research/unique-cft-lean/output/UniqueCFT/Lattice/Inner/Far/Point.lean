module

public import UniqueCFT.Lattice.Inner.Far.Penalty
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the selected angles pay for the full addition of the second
arm. Elsewhere pay only for the negative part of the signed change
in the four entropies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric Real UniqueCFT.Entropy.Sweep.Inner.Polygon QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

variable (ν : CriticalState) {β b θ m t : ℝ}


private theorem angle_open {a : ℝ} (hβ : 0 < β)
    (ha : a ∈ Icc (β/128) (π-β/128)) : a ∈ Ioo 0 π :=
  ⟨by linarith only [ha.1,hβ],by linarith only [ha.2,hβ]⟩

private theorem payment {a G Y : ℝ} (hβ : 0 < β) (hm : 0 ≤ m)
    (ha : a ∈ Icc (β/128) (π-β/128))
    (hh : Y ≤ G + capDrop (planeEntropy ν) (exp t) m a)
    (hu : armTerm ν β t a ≤ fullPay ν β b t θ) :
    (exp t)^2 * Y ≤ (exp t)^2 * G + fullPay ν β b t θ := by
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add_right ((armTerm_covers ν hβ hm ha t).trans hu) _

theorem point_pay (hβ : β ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc 0 (β/4))
    (hθ : θ ∈ Ioo (-π) π) (hm : 0 ≤ m) (t : ℝ) :
    let r := exp t
    let P := back m (tilt b) r
    let R := outgoing m (tilt b) (3*β/8) (skew β) r
    r^2 * (Sector.core (β/4) b).indicator (fun φ => armGain (planeEntropy ν) P R
      (capPoint r 0 φ)) θ ≤
      r^2 * fourPrice (planeEntropy ν) P R (capPoint r 0 θ) + fullPay ν β b t θ := by
  intro r P R
  have h := planeStripEntropy ν
  have hf := planeEntropy_horizontalFlip ν
  have he := planeExteriorDecay ν
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := fullPay_parts ν hβ.1 b t θ
  have hr : 0 < r := exp_pos _
  have hw : R ⊆ front m (3*β/8) r := fun _ hz => hz.1.2
  have hl : R ⊆ front m (-skew β) r := fun _ hz => hz.2
  by_cases hu : θ ∈ Sector.core (β/4) b
  · have hx : 3*β/8 - θ ∈ Icc (β/128) (π-β/128) := by
      have hθ' := Sector.core_subset hb.1 hu
      constructor <;> linarith only [hθ'.1,hθ'.2,hβ.1,hβ.2,pi_gt_three]
    have hy : θ - tilt b ∈ Ioo 0 π :=
      ⟨(Sector.core_shift (by linarith only [hβ.2]) hb.1 hu).1.1,
        ((Sector.core_shift (by linarith only [hβ.2]) hb.1 hu).1.2.trans_lt hθ.2)⟩
    rw [indicator_of_mem hu]
    exact payment ν hβ.1 hm hx
      (pay_front h hf he hr hm (angle_open hβ.1 hx) hw (.inr ⟨rfl,hy⟩)) h₂
  rw [indicator_of_notMem hu]
  rcases angle_regions hβ hb hθ with hx|hx|hx|hx
  · exact payment ν hβ.1 hm hx (pay_back h he hr hm (angle_open hβ.1 hx) _ _) h₁
  · exact payment ν hβ.1 hm hx
      (pay_front h hf he hr hm (angle_open hβ.1 hx) hw (.inl le_rfl)) h₂
  · exact payment ν hβ.1 hm hx
      (pay_front h hf he hr hm (angle_open hβ.1 hx) hl (.inl le_rfl)) h₃
  · have hq : -skew β - (θ-2*π) = 2*π-skew β-θ := by ring
    have hy := pay_front h hf he hr hm
      (angle_open hβ.1 (show -skew β - (θ-2*π) ∈ Icc (β/128) (π-β/128) by rwa [hq]))
      hl (.inl (le_refl 0))
    rw [cap_cycle,hq] at hy
    exact payment ν hβ.1 hm hx hy h₄

end UniqueCFT.Entropy.Sweep.Inner.Far
end
