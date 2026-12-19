module

public import StressTensor.IsingIII.RealTime.Reflection
public import StressTensor.IsingIII.RealTime.Segment
public import UniqueCFT.Conformal.Domain.TraceFrame
import Mathlib.Tactic.Linarith

/-! An insertion between two positive gaps as a bounded operator on the
original magnetic Hilbert space. The radius can be changed independently
of both endpoint vectors. The two heat identities therefore hold for
one and the same insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

abbrev tangent (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) := (Probe.full h p).isSubsequentialScalingLimit ha

theorem past_exterior (y : Place) (s : ℝ) :
    below (-s) ⊆ Joint.exterior (join 0 y) s := by
  intro q hq
  change s < dist q (join 0 y)
  have he := dist_le_pi_dist q (join 0 y) 0
  rw [Real.dist_eq, join_zero, sub_zero] at he
  exact (lt_of_lt_of_le (show s < -q 0 by linarith only [show q 0 < -s from hq])
    (neg_le_abs _)).trans_le he

theorem future_exterior (y : Place) (t : ℝ) :
    above t ⊆ Joint.exterior (join 0 y) t := by
  intro q hq
  change t < dist q (join 0 y)
  have he := dist_le_pi_dist q (join 0 y) 0
  rw [Real.dist_eq, join_zero, sub_zero] at he
  exact (lt_of_lt_of_le (show t < q 0 from hq) (le_abs_self _)).trans_le he

theorem inside_time (y : Place) (ρ : ℝ) :
    Metric.ball (join 0 y) ρ ⊆ above (-ρ) ∩ below ρ := by
  intro q hq
  have he := (dist_le_pi_dist q (join 0 y) 0).trans_lt (Metric.mem_ball.mp hq)
  rw [Real.dist_eq, join_zero, sub_zero] at he
  exact abs_lt.mp he

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p)
    (y : Place) (A : Tensor) {s t u v ρ : ℝ}

theorem capped (q : Point 2) (A : Tensor) (hr : 0 < ρ) :
    Joint.Capped (μ := Probe.law μ p) (D.data.stress q ρ A) :=
  ((D.coherent q).1 A).bound _ hr

/-- The real Euclidean shell, before multiplication by the Wick phase. -/
def bare (hs : 0 < s) (ht : 0 < t) : GNS.space R →L[ℂ] GNS.space R :=
  segment M (tangent h p ha) (D.capped (join 0 y) A (lt_min hs ht)) (-s) t

theorem bare_eq (hs : 0 < s) (ht : 0 < t) (hρ : 0 < ρ) (hle : ρ ≤ min s t) :
    D.bare M y A hs ht = segment M (tangent h p ha) (D.capped (join 0 y) A hρ) (-s) t := by
  rcases hle.eq_or_lt with he | he
  · subst ρ
    rfl
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  rw [bare, segment_inner, segment_inner]
  apply Eq.symm
  refine multiplier_exchange _ _ (fun _ hz => ((D.coherent _).1 A).pair hρ he hz) ?_ ?_
  · exact record_mono (past_exterior y _) (receive_left M _ (neg_le_neg (min_le_left _ _)) _)
  · exact record_mono (future_exterior y _) (receive_right M _ (min_le_right _ _) _)

theorem bare_integral (hs : 0 < s) (ht : 0 < t) (hρ : 0 < ρ) (hle : ρ ≤ min s t)
    (ξ η : GNS.space R) :
    ⟪ξ, D.bare M y A hs ht η⟫_ℂ =
      ∫ ω, conj (M.receiveIso (tangent h p ha) (-s) ξ ω) *
        (D.data.stress (join 0 y) ρ A ω : ℂ) * M.receiveIso (tangent h p ha) t η ω
          ∂(Probe.law μ p).toMeasure := by
  rw [D.bare_eq M y A hs ht hρ hle, segment_integral]

theorem bare_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Tensor) (y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t),
      ‖D.bare M y A hs ht‖ ≤ ((min s t)^3)⁻¹ * (B * ‖D.W A‖) := by
  obtain ⟨B, hB, hb⟩ := D.shell_bound
  refine ⟨B, hB, ?_⟩
  intro A y s t hs ht
  have hp := lt_min hs ht
  exact segment_norm M (tangent h p ha) _ (by positivity) (hb A (join 0 y) _ hp) _ _

theorem bare_left (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hus : u ≤ s)
    (ξ η : GNS.space R) :
    ⟪ξ, D.bare M y A hs ht η⟫_ℂ =
      ⟪(timeHeat R).T (s-u) ξ, D.bare M y A hu ht η⟫_ℂ := by
  have hp := lt_min hu ht
  have hf : D.data.stress (join 0 y) (min u t) A ∈
      Radial.localSpace (Probe.law μ p) (above (-u)) := by
    refine Radial.localSpace_mono _ ?_ (D.localized _ A hp)
    intro q hx
    change -u < q 0
    exact lt_of_le_of_lt (neg_le_neg (min_le_left u t)) (inside_time y (min u t) hx).1
  rw [D.bare_eq M y A hs ht hp (min_le_min_right t hus), bare,
    segment_left M _ _ (neg_le_neg hus) (by linarith) hf, show -u - -s = s-u by ring]

theorem bare_right (hs : 0 < s) (ht : 0 < t) (hv : 0 < v) (hvt : v ≤ t)
    (ξ η : GNS.space R) :
    ⟪ξ, D.bare M y A hs ht η⟫_ℂ =
      ⟪ξ, D.bare M y A hs hv ((timeHeat R).T (t-v) η)⟫_ℂ := by
  have hp := lt_min hs hv
  have hf : D.data.stress (join 0 y) (min s v) A ∈
      Radial.localSpace (Probe.law μ p) (below v) := by
    refine Radial.localSpace_mono _ ?_ (D.localized _ A hp)
    intro q hx
    change q 0 < v
    exact lt_of_lt_of_le (inside_time y (min s v) hx).2 (min_le_right s v)
  rw [D.bare_eq M y A hs ht hp (min_le_min_left s hvt), bare,
    segment_right M _ _ (by linarith) hvt hf]

theorem bare_reflect (i j : Fin 3) (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪ξ, D.bare M y (component i j) hs ht η⟫_ℂ =
      ((sign i * sign j : ℝ) : ℂ) * conj ⟪η, D.bare M y (component i j) ht hs ξ⟫_ℂ := by
  have hp := lt_min hs ht
  rw [D.bare_eq M y _ ht hs hp (min_comm s t).le, bare,
    segment_reflect M _ _ (D.reflect_component (join_zero 0 y) _ i j), neg_neg]

end Source
end StressTensor.IsingIII.RealTime
end
