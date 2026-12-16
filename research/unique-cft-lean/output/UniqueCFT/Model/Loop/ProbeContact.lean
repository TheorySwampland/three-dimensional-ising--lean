module

public import UniqueCFT.Model.Loop.CollarExact
public import UniqueCFT.Model.Loop.Collar
public import UniqueCFT.Model.Loop.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the mesh transfer distinct from the short-arm modulus.
In particular, the threshold for the latter depends only on the
reconstructed law, even when a physical radius is selected later. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Collar.Probe Set Metric
open Real Filter
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α ε : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

def ProbeContact (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (t : ℕ → ℝ) : Prop :=
  ∀ {b δ ℓ}, Short 1 b δ ℓ → 0 < ℓ → ∃ U V, Envelope 1 b δ ℓ U V ∧
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 1) U V

theorem probe_reading (h : FixedArmLimit hμ hR α t) (hα : 0 < α) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ {δ ℓ}, Short 1 b δ ℓ → 0 < ℓ →
      ∀ v, ProbeContact hμ hR v →
      ∃ U V, Envelope 1 b δ ℓ U V ∧
        ∀ᶠ j in atTop, Curve.reading (planeEntropy ν) (exp (v j)) (ball 0 1) U V < ε*ℓ*b := by
  have hs := h.short_wings hα h.fractional (show (0:ℝ) ≤ 68 by norm_num)
    (show 0 < ε/16 by positivity)
  have ht : Tendsto (fun b : ℝ => 8*b) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hm : Continuous (fun b : ℝ => 8*b) := by fun_prop
      simpa only [mul_zero] using (hm.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact show 0 < 8*b by positivity
  filter_upwards [ht.eventually hs,self_mem_nhdsWithin] with b hb (hp : 0 < b) δ ℓ g hl v hv
  obtain ⟨U,V,e,hc⟩ := hv g hl
  have hm := hb 1 (ℓ/1) one_pos ⟨by positivity,by linarith only [g.short]⟩ U V
    e.windows.left e.windows.right e.windows.left_bound e.windows.right_bound e.rear e.front
  have hq := (ENNReal.le_ofReal_iff_toReal_le hc.1 (by positivity : 0 ≤ ε/16*(ℓ/1)*(8*b))).mp hm
  exact ⟨U,V,e,hc.2.eventually_lt_const (hq.trans_lt
    (by linarith only [mul_pos (mul_pos he hl) hp]))⟩

end UniqueCFT.FixedArmLimit
end
