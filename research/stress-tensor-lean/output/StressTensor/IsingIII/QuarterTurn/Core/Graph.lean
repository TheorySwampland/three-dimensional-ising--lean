module

public import StressTensor.IsingIII.QuarterTurn.Core.Strip
import Mathlib.Tactic.Ring

/-! Identification on a bounded spectral window and passage to the
unbounded quarter-turn graph. Only scalar continuations on the total
family are needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Core

open Complex Filter UniqueCFT
open UniqueCFT.Modular (motion low low_tendsto standard)
open UniqueCFT.Modular.Borchers (strip interior interior_open interior_le punctured_le)
open UniqueCFT.Modular.Inclusion (base_point top_point strip_unique_top)
open scoped Real Topology InnerProductSpace
open UniqueCFT.Modular.Inclusion (smooth smooth_real smooth_differentiable low_inner)
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y : H}

/-- Rescaling the strip parameter to physical rapidity. -/
theorem half_top (t : ℝ) :
    ((t : ℂ) + π * I) / 2 = (↑(t / 2) : ℂ) + ↑(π / 2 : ℝ) * I := by
  push_cast
  ring

theorem window_eq (ha : ∀ v, Admits S x y v) (n : ℕ) :
    smooth S n (↑(π / 2 : ℝ) * I) x = low S n y := by
  apply ext_inner_right ℂ
  intro v
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (window_selfAdjoint S n (π / 2))
  rw [hs.apply_clm, low_inner]
  obtain ⟨F,hF⟩ := ha (low S n v)
  let g := fun z : ℂ => ⟪x, smooth S n (z / 2) v⟫_ℂ
  have hg : Differentiable ℂ g :=
    (innerSL ℂ x).differentiable.comp
      (((smooth_differentiable S n).comp (differentiable_id.div_const 2)).clm_apply
        (differentiable_const v))
  have he (t : ℝ) : g t = F t := by
    rw [hF.bottom, ← smooth_real, ofReal_div, ofReal_ofNat]
  have ht := strip_unique_top hg.differentiableOn hg.continuous.continuousOn
    hF.hol hF.cont he 0
  rw [hF.top, zero_div, Modular.motion_zero] at ht
  dsimp only [g] at ht
  rw [half_top, zero_div, ofReal_zero, zero_add] at ht
  exact ht

theorem graph_of_total {R : WightmanFamily 2} (hs : Standard R)
    {ξ η : GNS.space R} {ι : Type*} {v : ι → GNS.space R}
    (hv : GNS.Spectrum.Wick.Total v)
    (ha : ∀ i, Admits (standard hs.1 hs.2) ξ η (v i)) : E R ξ η := by
  refine ⟨hs, (low_tendsto (standard hs.1 hs.2) η).congr fun n => ?_⟩
  exact (window_eq (admits_of_total hv ha) n).symm

end StressTensor.IsingIII.QuarterTurn.Core
end
