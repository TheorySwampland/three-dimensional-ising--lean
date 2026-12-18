module

public import StressTensor.ParityBridge.WindowScale
public import StressTensor.ParityBridge.WindowTurn
public import StressTensor.Cone.Mask

/-! The class of admissible mollified two-reading orbit sums is
preserved by every finite composition of changes used in the cone.
The scale multiplier is independent of the seed and smoothing radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Orbit (Seed smoothSum)

variable {d : Fin 4} {R Δ : ℝ} {f : Point 2 → ℝ}
    {τ : TemperedField → TemperedField}

theorem smoothSum_width {r : Seed} {s t : ℝ} {hs : 0 < s} {ht : 0 < t} (h : s = t) :
    smoothSum r s hs d R f = smoothSum r t ht d R f := by
  subst t
  rfl

theorem Window.change (hw : Window d R f) (hc : Change Δ τ) :
    ∃ (d' : Fin 4) (R' : ℝ) (f' : Point 2 → ℝ) (k : ℝ), Window d' R' f' ∧
      ∃ hk : 0 < k, ∀ (r : Seed) (s : ℝ) (hs : 0 < s),
        smoothSum r s hs d R f ∘ τ = smoothSum r (k*s) (mul_pos hk hs) d' R' f' := by
  induction hc generalizing d R f with
  | unit =>
    refine ⟨d,R,f,1,hw,one_pos,fun r s hs => ?_⟩
    exact smoothSum_width (one_mul s).symm
  | scale t =>
    exact ⟨_,_,_,_,hw.scale Δ t,Real.exp_pos (-t),fun r s hs => hw.smoothSum_scale r s hs Δ t⟩
  | turn h =>
    refine ⟨_,_,_,1,hw.turn h,one_pos,fun r s hs => ?_⟩
    rw [hw.smoothSum_turn h]
    exact smoothSum_width (one_mul s).symm
  | comp _ _ ihg ihh =>
    obtain ⟨d₁,R₁,f₁,k₁,hw₁,hk₁,h₁⟩ := ihg hw
    obtain ⟨d₂,R₂,f₂,k₂,hw₂,hk₂,h₂⟩ := ihh hw₁
    refine ⟨d₂,R₂,f₂,k₂*k₁,hw₂,mul_pos hk₂ hk₁,fun r s hs => ?_⟩
    rw [← Function.comp_assoc, h₁ r s hs, h₂ r (k₁*s) (mul_pos hk₁ hs)]
    exact smoothSum_width (mul_assoc k₂ k₁ s).symm

end StressTensor.Cone
end
