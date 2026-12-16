module

public import UniqueCFT.Lattice.Strip.Window.Perturb
import Mathlib.Tactic.Linarith

/-! Bounded strong recovery and outer localization are stable under
controlled changes of the finite density matrices. The two quadratic
lower bounds are transported by changing the scalar minorants by a
vanishing amount. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Mutual PulseWord.Algebra
open scoped Matrix.Norms.L2Operator

private theorem transport {u v : ℕ → ℝ} {x : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto (fun n => v n - u n) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 x) := by
  simpa only [sub_add_cancel, zero_add] using hv.add hu

private theorem transport_lower {u v : ℕ → ℝ} {x : ℝ}
    (hu : SquareLower u x) (hv : Tendsto (fun n => v n - u n) atTop (𝓝 0)) :
    SquareLower v x := by
  intro η hη
  obtain ⟨f, g, a, b, hf, hg, hx, h⟩ := hu η hη
  refine ⟨f, fun n => g n - (v n - u n), a, b, hf, ?_, hx, fun n => ?_⟩
  · simpa only [sub_zero] using hg.sub hv
  · linarith only [h n]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}
  {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
  {ρ σ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ}

/-- Recovery by uniformly bounded test words. Their individual norm
bounds can depend on the continuum trial. -/
def RecoversBounded (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ u : Trial A B, ∃ Y Z : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
    BoundedTest Y ∧ BoundedTest Z ∧
    Tendsto (fun n => (ρ n * Y n).trace) atTop (𝓝 (inner ℂ Ω (u.joint Ω)).re) ∧
    Tendsto (fun n => domainSquare (ρ n) (Y n) (Z n)) atTop (𝓝 (‖u.joint Ω‖ ^ 2)) ∧
    Tendsto (fun n => rangeSquare (product (ρ n)) (Y n) (Z n)) atTop (𝓝 (‖u.reference Ω‖ ^ 2))

theorem Aligned.inner (h : Aligned ρ σ) (hi : RecoversBounded ρ Ω A B) :
    InnerTrials σ Ω A B := by
  intro u
  obtain ⟨Y, Z, hY, hZ, hr, hd, hs⟩ := hi u
  refine ⟨Y, Z, transport hr (h.linear hY), transport hd ?_, transport hs ?_⟩
  · simp only [domainSquare, add_sub_add_comm]
    simpa only [add_zero] using (h.domain hY).add (h.domain hZ)
  · simp only [rangeSquare, add_sub_add_comm]
    simpa only [add_zero] using (h.range hY).add (h.range hZ)

theorem Aligned.outer (h : Aligned ρ σ) (ho : OuterTrials ρ Ω A B) :
    OuterTrials σ Ω A B := by
  intro T hT φ hφ
  obtain ⟨ψ, hψ, r, d, s, hw, hc⟩ := ho T hT φ hφ
  have hk := (hφ.comp hψ).tendsto_atTop
  exact ⟨ψ, hψ, r, d, s,
    ⟨transport hw.linear ((h.linear hT).comp hk),
      transport_lower hw.domain ((h.domain hT).comp hk),
      transport_lower hw.range ((h.range hT).comp hk)⟩, hc⟩

end UniqueCFT.StripWindow
end
