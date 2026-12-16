module

public import UniqueCFT.Model.FiniteArm.Trial
public import UniqueCFT.Model.FiniteBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The positive-step tables on the completed lattice tangent. The
fee is selected from original lattice secants. Its integral bound is
uniform over every realization satisfying the same base estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Entropy Entropy.FiniteArm Entropy.Pulse Entropy.Sweep
open Geometry.Wedge Geometry.Pulse Modular.Table GNS.Spectrum ContactTransfer
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {φ : NormalizationTest} {t : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α p γ B D C : ℝ} {N : ℕ}

def trialBound (α γ B D C : ℝ) :=
  (Pressure.Budget.weight * 17) * (shiftCost α Pressure.Budget.factor * windowBound α γ B D C)

theorem trialBound_nonneg (hγ : 2*α < 1-γ) (ha : α < 1/2)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) : 0 ≤ trialBound α γ B D C :=
  mul_nonneg (mul_nonneg Pressure.Budget.weight_pos.le (by norm_num))
    (mul_nonneg (shiftCost_pos _ _).le (windowBound_nonneg hγ ha hB hD hC))

theorem PolygonMean.tangent_of_stages (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (ha : α < 1/2) (hγ : 2*α < 1-γ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : Isolated.StripConstant ν C)
    (hN : ∀ n ≥ N, ∃ m : ℕ, 0 < m ∧ Guard (dyadic n) (Geometry.Pulse.Short.fraction m))
    (hμ : IsSubsequentialScalingLimit ν φ (fun i => exp (-(t i))) μ)
    (hR : IsWightmanReconstruction μ R) (ht : Tendsto t atTop atTop)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D)
    (hs : let N₀ := (completedGround hμ hR).net
      IsolatedCost (GNS.vacuum R) (planeNet N₀) → ThinRange (GNS.vacuum R) (planeNet N₀) →
        ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
          StageRows (completedKinematics hμ hR) (GNS.vacuum_information R) r) :
    Tangent ν pulseCosts α 8 (trialBound α γ B D C) N t
      (netArm (GNS.vacuum R) (planeNet (completedGround hμ hR).net))
      (physicalStrip μ) (scaledFees (Pressure.Budget.fees (windowCost ν t C))) := by
  obtain ⟨hi,hw,hx⟩ := h.windows hμ hR ht hc hα ha hγ hB hD hb
  let K := GNS.completed_cuts hμ hR hi
  have hz := (h.window_series hα ha hγ hB hD hc.1 hb).2
  have hq := GNS.completed_short_budget_ae hμ hR K hi hw hz.nonneg
    (hz.dyadic_radii (by linarith)) hx
  have hu := h.contacts hμ hR ht hα hB hb
  have hd := hu.mono fun _ hu => hu.law
  have hv := GNS.vacuum_information R
  have hm := GNS.completed_local hμ hR
  have hp := GNS.completed_net_trials hμ hR ht
  obtain ⟨F,he,hn,hf⟩ := netArm.representative hv.unit hm
    (Eventually.of_forall fun u => GNS.completed_cover hμ hR (exp u)) hd
  have hg := h.growth_of_same hα hB hD hv.unit ht hb hd hp he hn hf
  refine Tangent.of_net ν hv ht hd hp (by norm_num) (he.symm.arms hg.arms)
    (Pressure.Budget.fees_budget hz) ?_
  intro n hn'
  obtain ⟨m,hm',hh⟩ := hN n hn'
  exact ⟨_,hh,table_step hμ hR hi (fun r _ =>
    GNS.completed_comparison_of_range hμ hR K hw (2*r)) hq (hs hi hw) hu n hm'⟩

end UniqueCFT.Selection.FiniteArm
end
