module

public import StressTensor.IsingIII.RealTime.Multiplier
public import StressTensor.Joint.Fusion.Local

/-! Change both shell radii against arbitrary exterior complex vectors.
At each replacement the other multiplier is local to the exterior of
the shell being replaced. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Radial (Ambient)
open Joint RealTime
open scoped InnerProductSpace

variable {η : FieldLaw} {f g : Ambient η}

/-- Bounded real readings act by commuting multipliers on complex L². -/
theorem multiplier_comm (hf : Capped (μ := η) f) (hg : Capped (μ := η) g)
    (Y : Bulk η) :
    multiplier hf (multiplier hg Y) = multiplier hg (multiplier hf Y) := by
  apply Lp.ext
  filter_upwards [multiplier_ae hf (multiplier hg Y), multiplier_ae hg (multiplier hf Y),
    multiplier_ae hf Y, multiplier_ae hg Y] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, mul_left_comm]

theorem multiplier_commute (hf : Capped (μ := η) f) (hg : Capped (μ := η) g) :
    Commute (multiplier hf) (multiplier hg) :=
  ContinuousLinearMap.ext (multiplier_comm hf hg)

variable {F G : ℝ → Ambient η} {q p : Point 2} {b r : ℝ} {X Y : Bulk η}

/-- Shrinking both radii preserves the matrix element between any
two vectors supported outside both original shells. -/
theorem pair_exchange (hf : ShellLaw q F) (hg : ShellLaw p G)
    (hb : 0 < b) (hbr : b ≤ r) (hd : r + r < dist q p)
    (hxq : X ∈ record η (exterior q r)) (hxp : X ∈ record η (exterior p r))
    (hyq : Y ∈ record η (exterior q r)) (hyp : Y ∈ record η (exterior p r)) :
    ⟪X, multiplier (hf.bound r (hb.trans_le hbr))
      (multiplier (hg.bound r (hb.trans_le hbr)) Y)⟫_ℂ =
    ⟪X, multiplier (hf.bound b hb) (multiplier (hg.bound b hb) Y)⟫_ℂ := by
  rcases hbr.eq_or_lt with rfl | hlt
  · rfl
  have hr := hb.trans hlt
  have hd' : r + b < dist p q := by
    rw [dist_comm]
    exact (add_le_add_right hbr r).trans_lt hd
  have hF := multiplier_exchange (hf.bound b hb) (hf.bound r hr)
    (fun _ hu => hf.pair hb hlt hu) hxq
    (multiplier_local (hg.bound r hr) (hg.far hr hd) hyq)
  have hG := multiplier_exchange (hg.bound b hb) (hg.bound r hr)
    (fun _ hu => hg.pair hb hlt hu)
    (multiplier_local (hf.bound b hb) (hf.far hb hd') hxp) hyp
  rw [multiplier_symmetric, multiplier_symmetric] at hG
  exact hF.symm.trans hG.symm

end StressTensor.IsingIII.OPE.Buffered
