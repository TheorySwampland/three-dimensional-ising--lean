module

public import UniqueCFT.Model.FiniteArm.Rate
public import UniqueCFT.Model.RowPhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Allow the physical step to vary monotonically with radius. Countably
many relative lengths can be tested on one full-measure set of radii.
Both the speed and the step are chosen before the long-word limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Entropy Entropy.FiniteArm
open Entropy.Pulse Entropy.Pulse.SharedRows Entropy.PulseWord Entropy.PulseWord.Algebra
open Entropy.Sweep Modular.Table Filter Set MeasureTheory Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Selection.FiniteArm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H}
    {s z : ℝ} {m n : ℕ} {d : RailSchedule N Ω (exp s)} {v : Vacuum Ω} {G : ℝ → ℝ}

theorem pulse_speed (hs : 0 < s) (hm : 0 < m) (n : ℕ) :
    Speed s (2*dyadic n*s) (shoulder m) (velocity s m) :=
  ⟨hs,mul_pos (mul_pos two_pos (dyadic_pos n)) hs,shoulder_pos m,shoulder_lt hm,subluminal hs hm⟩

theorem movement_mono (n : ℕ) : MonotoneOn (fun r => 2*dyadic n*r) (Ioi 0) :=
  fun _ _ _ _ he => mul_le_mul_of_nonneg_left he (mul_pos two_pos (dyadic_pos n)).le

theorem pulse_table (hd : Law (netContact Ω (planeNet N) (exp s)))
    (q : Pulse.Short.Budget d v G) (l : Pulse.Short.Line d v z)
    (hm : 0 < m) (ht : Tile.Tested d v (pulse_speed (exp_pos s) hm n)) :
    ∃ (b : ℝ) (T : Path.Table Ω (netContact Ω (planeNet N) (exp s)) (2*dyadic n*exp s) b),
      Path.Short T.loss T.signed (armLimit (netContact Ω (planeNet N) (exp s)))
        (8*(2*dyadic n*exp s)) (pulseCosts.short (scaledFees G) (dyadic n) (fraction m) s) ∧
      2*exp s*b ≤ -(2*exp s*z) + pulseCosts.cap (scaledFees G) (dyadic n) (fraction m) s := by
  let u := pulse_speed (exp_pos s) hm n
  have hb := q.guard l u (margin (exp_pos s) hm) (velocity_pos (exp_pos s) hm)
    (mean_margin (exp_pos s) m)
  obtain ⟨T,hT⟩ := ht.finite_table hd (fun _ => q.dyadic_word hm u) hb
  rw [pulse_short]
  exact ⟨_,T,hT,pulse_guard q.nonneg s z n m⟩

end Selection.FiniteArm

namespace GNS

open Entropy.Planar Spectrum Selection.FiniteArm

variable {ν : CriticalState} {φ : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν φ mesh μ)
    (hR : IsWightmanReconstruction μ R)
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))

include hc

theorem moving_tube_duality {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, MonotoneOn (f i) (Ioi 0)) :
    let N := (completedGround hμ hR).net
    ∀ᵐ r : ℝ, ∀ (j : ι) (τ k : ℝ), ∀ s : Speed r (f j r) τ k,
      RailSchedule N (vacuum R) r → RailMotion N (vacuum R) r → TubeDuality N s := by
  let D := canonical (ν := ν) hμ
  let M := planeNet (completedGround hμ hR).net
  have ho : Notch.Outer M := by
    unfold M
    rw [D.represent_planeNet_eq (ν := ν) hμ (Wick.orientedPlane hμ hR)
      (represented_disk hμ hR D)]
    exact D.notch_outer (ν := ν) hμ (Wick.orientedPlane hμ hR)
  have he : ∀ᵐ r : ℝ, ∀ i, ¬ (0 < r ∧ 0 ≤ f i r ∧ ∃ w : PulseWord.Path,
      ¬ GoodTube M r (duration (f i r) w)) := by
    apply ae_all_iff.mpr
    intro i
    simpa only [ae_iff,not_not,mem_ofPred_eq] using
      (countable_bad_mesh ho (completed_local hμ hR).isotone (f i) (hf i)).measure_zero
        (volume : Measure ℝ)
  filter_upwards [he] with r hr
  intro i τ k s d V
  exact completed_tube_duality hμ hR hc d s V (fun w => of_not_not fun hn =>
    hr i ⟨s.radius,s.step.le,w,hn⟩)

end GNS

end UniqueCFT
end
