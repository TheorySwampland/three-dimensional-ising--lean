module

public import UniqueCFT.Selection.Loop.Repair.Price
public import UniqueCFT.Model.Loop.Repair.Lower
public import UniqueCFT.Model.Loop.Join.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The estimate on each sign-preserving contact has a common
lattice threshold over the entire testing band. Thus both aperture
multipliers can be used with the original law of the experiment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter Set MeasureTheory Real Entropy Entropy.Sweep
open Entropy.Sweep.Inner.Saturation Entropy.Repair.Warp GNS.Spectrum
open Entropy.Repair.BackPlace (Controls)
open Selection Selection.Loop.Lower Geometry.FourArc
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {P : AngularProfile}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem lower_of_exchange (h : FixedArmLimit hμ hR P.α t)
    (d : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Tight)
    (hu : ∀ η > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR P.α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
      ∀ᶠ n in atTop, ∀ β ∈ Icc (ε/4) ε, ∀ T ∈ Icc (4:ℝ) 8,
        ∃ g ρ, g.T = T ∧ Controls g β (10^6*ε) ρ ∧
          Anchor.exchange (planeEntropy ν) (magnify (exp (v n)) (Entropy.Repair.Warp.active g))
            (magnify (exp (v n)) (first g)) (magnify (exp (v n)) (last g ρ)) ≤ η*ε) :
    EndpointTransfer.Lower Q d t := by
  refine ⟨10000,by norm_num,?_⟩
  intro m hm u he
  have hm' : 10000 ≤ m := by
    rcases hm with h₁|h₂
    · rw [h₁]
    rw [Set.mem_singleton_iff.mp h₂]
    norm_num
  apply h.lower_of_uniform P.kernel d hQ
  intro δ hδ
  have hh := hu (δ/131072) (by positivity)
  filter_upwards [P.small.eventually hh,he,u.small.eventually eventually_ordered]
    with i hi hj ho v hv hr
  filter_upwards [hi v hv hr] with n hn
  intro β hβ T ht
  obtain ⟨g,ρ,ht',hc,hx⟩ := hn β hβ T ht
  have hw : 10000*β ≤ u.angle i := by
    rw [hj]
    exact mul_le_mul (le_refl _) hβ.2 hc.angle.le (by norm_num : (0:ℝ)≤10000)
      |>.trans (mul_le_mul_of_nonneg_right hm' (P.admissible i).1.le)
  exact slice_small hc ht' (exp_pos _) ho hw d.entropy (planeExteriorDecay ν) hδ hβ.1 hx

end UniqueCFT.FixedArmLimit
end
