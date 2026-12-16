module

public import UniqueCFT.Entropy.Pulse.Family
public import UniqueCFT.Entropy.Pulse.ArmReserve
public import UniqueCFT.Entropy.Pulse.Position

/-! Instantiate all the physical cuts on the spacetime net. The disk
and both path arms have their own interior tests; no test hypothesis
on a complete arm or a complete disk is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter Sweep
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {R h τ k b : ℝ}

/-- Local algebra input common to all lengths and all pulse schedules. -/
structure LocalData (N : Net H) (Ω : H) : Prop where
  locality : Local N.alg
  cyclic : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω
  matrix : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U)

namespace LocalData

variable (d : LocalData N Ω)
include d

theorem cuts (s : Speed R h τ k) (hg : Gluing N R h τ k) (u : Frames N Ω h τ k) :
    Cuts Ω (fun p => N.alg (pathArm R h τ k false p)) (N.alg (disk R))
      (fun q => N.alg (pathArm R h τ k true q)) u.op :=
  hg.cuts u d.locality s.step s.shoulder s.short
    ((locallyApproximable_of_bounded N d.matrix).disk_test d.locality d.cyclic s.radius)
    (fun _ _ => (locallyApproximable_of_bounded N d.matrix).pathArm_test d.locality d.cyclic
      s.radius s.step s.shoulder s.short ((mul_comm _ _).trans_lt s.subluminal))

theorem realizes (v : Vacuum Ω) (s : Speed R h τ k) (hg : Gluing N R h τ k)
    (u : Frames N Ω h τ k) :
    (spatialGain Ω).cut.Realizes (full N Ω R h τ k) :=
  (d.cuts s hg u).realizes v

theorem family (v : Vacuum Ω) (hR : 0 < R) (hk : R*|k| < 1) (hτ : 0 < τ) (hτ' : τ < 1/4)
    {step cap error : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hs : Tendsto step atTop (𝓝[>] 0)) (hb : Tendsto cap atTop (𝓝 b))
    (he : Tendsto (fun n => error n / step n) atTop (𝓝 0))
    (hg : ∀ᶠ n in atTop, Gluing N R (step n) τ k)
    (hu : ∀ᶠ n in atTop, Nonempty (Frames N Ω (step n) τ k))
    (hc : ∀ᶠ n in atTop, ∃ d : Costs N Ω R (step n) τ k (cap n),
      Path.Short (fun p q => (full N Ω R (step n) τ k p q).toReal) d.signed
        (armLimit (netContact Ω (planeNet N) R)) (A * step n) (error n)) :
    Nonempty (Family N Ω R τ k b) := by
  refine ⟨⟨hτ,hτ',A,hA,step,cap,error,hs,hb,he,?_,hc⟩⟩
  filter_upwards [hg,hu,(tendsto_nhdsWithin_iff.mp hs).2] with n h₁ h₂ h₃
  exact d.realizes v ⟨hR,h₃,hτ,hτ',hk⟩ h₁ h₂.some

end LocalData
end UniqueCFT.Entropy.Pulse
end
