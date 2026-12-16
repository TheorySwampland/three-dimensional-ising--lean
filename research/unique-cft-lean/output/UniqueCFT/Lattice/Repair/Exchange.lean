module

public import UniqueCFT.Lattice.Repair.Host
public import UniqueCFT.Lattice.Loop.Splice.Warp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two host windows may use different outer cutoffs. Each is
chosen once for the whole band, after the common tail estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Filter Metric Set Sweep Sweep.Anchor Sweep.Splice QFTModel.Ising3D
open BackPlace (Controls)

variable {g₀ : Bend} {ε η d : ℝ} {N : ℕ → ℝ}

theorem Host.exchange (h : Host ε g₀ d) (ν : CriticalState)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < N n) (hη : 0 < η)
    (hf : ∃ᶠ L in atTop, ∀ᶠ n in atTop,
      Curve.reading (planeEntropy ν) (N n) (ball 0 (Geometry.RepairRadius.small (1/1000)))
        (tail g₀ (Geometry.RepairRadius.small (1/1000)) (bentWidth (1/1000) (10^6*ε)) L)
        (head g₀ (Geometry.RepairRadius.small (1/1000)) (bentWidth (1/1000) (10^6*ε))) <
        η/3 * ε)
    (hl : ∃ᶠ L in atTop, ∀ᶠ n in atTop,
      Curve.reading (planeEntropy ν) (N n) (Inward.ground (1/2000) (10^6*ε) 10000 d L)
        (Inward.right (1/2000) (10^6*ε) 10000 d)
        (Inward.left (1/2000) (10^6*ε) 10000 d L) < η/3 * ε) :
    ∀ᶠ n in atTop, ∀ β ∈ Icc (ε/4) ε, ∀ T ∈ Icc (4:ℝ) 8,
      ∃ g ρ, g.T = T ∧ Controls g β (10^6*ε) ρ ∧
        Anchor.exchange (planeEntropy ν) (magnify (N n) (active g)) (magnify (N n) (first g))
          (magnify (N n) (last g ρ)) ≤ η*ε := by
  obtain ⟨L₀,_,ht⟩ := exchange_bound ν hN hp (mul_pos (show 0 < η/3 by positivity) h.positive)
  obtain ⟨L₁,h₁,h₁'⟩ := (hf.and_eventually (eventually_ge_atTop 20)).exists
  obtain ⟨L,h₂,h₂'⟩ := (hl.and_eventually (eventually_ge_atTop (L₀+10))).exists
  filter_upwards [ht,h₁,h₂] with n hn hn₁ hn₂ β hb T hT
  obtain ⟨g,ρ,hg,hc,hw,hd,hr,he,hs⟩ := h.choose hT hb
  have hm := hn hc hw hd he (hc.range.2.trans_eq h.total.symm) h.depth hs h₁' h₂'
  rw [hr] at hm
  exact ⟨g,ρ,hg,hc,by linarith only [hm,hn₁,hn₂]⟩

end UniqueCFT.Entropy.Repair.Warp
end
