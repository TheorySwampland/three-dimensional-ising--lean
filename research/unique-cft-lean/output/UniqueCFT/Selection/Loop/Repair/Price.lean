module

public import UniqueCFT.Selection.Loop.Repair.Jacobian
public import UniqueCFT.Entropy.Repair.Warp.Amount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single physical sweep at fixed auxiliary total radius pays
for all same-sign pressure differences, simultaneously for all
azimuths. The prefactor from the angular integration is explicit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open Set Real MeasureTheory Geometry Geometry.FourArc Entropy Entropy.Sweep
open Entropy.Repair.Warp Anchor
open Entropy.Repair.BackPlace (Controls)
open scoped ENNReal

variable {g : Bend} {S : Finset Site → ℝ} {N M T β b ρ a ε δ : ℝ}

theorem slice_bound (h : Controls g β b ρ) (ht : g.T = T)
    (hN : 0 < N) (ha : Ordered a) (hm : 10000*β ≤ a)
    (hs : StripEntropy S M) (he : ExteriorDecay S) :
    slice S N a β T ≤ 32768 / ENNReal.ofReal β * ENNReal.ofReal
      (exchange S (magnify N (active g)) (magnify N (first g)) (magnify N (last g ρ))) := by
  rw [←bill_integral h hN hs he]
  have hb : β ∈ Ioc (0:ℝ) (1/100) := ⟨h.angle,by linarith only [h.angle_small]⟩
  apply slice_jacobian hN hb (measurable_bill h hN S)
  intro r hr hR x s hw hx hs' ψ hψ φ hφ ht'
  have hz : Section g r (T-r) s x β b ρ a :=
    ⟨h,hr,hR,by rw [sub_add_cancel,ht],hs',
      by rwa [show g.α = 3*β by linarith only [h.opening.angle]],hw.2,(radii hw).1.1,hm⟩
  exact hz.amount hN ha hs.submod hs.site hψ hφ ht'

theorem slice_small (h : Controls g β b ρ) (ht : g.T = T)
    (hN : 0 < N) (ha : Ordered a) (hm : 10000*β ≤ a)
    (hs : StripEntropy S M) (he : ExteriorDecay S) (hε : 0 < ε)
    (hb : δ/4 ≤ β)
    (hx : exchange S (magnify N (active g)) (magnify N (first g)) (magnify N (last g ρ)) ≤
      ε/131072 * δ) :
    slice S N a β T ≤ ENNReal.ofReal ε := by
  have hp := h.angle
  refine (slice_bound h ht hN ha hm hs he).trans ?_
  have hu : 0 < ENNReal.ofReal β := ENNReal.ofReal_pos.mpr hp
  rw [div_eq_mul_inv,mul_right_comm,←div_eq_mul_inv,ENNReal.div_le_iff hu.ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hε.le]
  have hz : (32768:ℝ≥0∞) = ENNReal.ofReal 32768 := by norm_num
  rw [hz,← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hx,mul_le_mul_of_nonneg_left hb hε.le]

end UniqueCFT.Selection.Loop.Lower
end
