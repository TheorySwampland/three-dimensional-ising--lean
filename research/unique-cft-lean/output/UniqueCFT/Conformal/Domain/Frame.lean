module

public import UniqueCFT.Conformal.Domain.GraphTrace
public import UniqueCFT.Conformal.Domain.Tube

/-! A frame of three future-directed translations. On real vectors the
translations commute with time evolution, hence preserve its generator
domain. Their continuation controls every one-variable slice of the
joint graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E} {P : Resolution M}

/-- The only commutation required here is with real-time translations. -/
def PreservesTime (U : OneParameterUnitaryGroup E) (T : E →L[ℂ] E) : Prop :=
  ∀ t x, T (U.U t x) = U.U t (T x)

namespace PreservesTime

variable {T R : E →L[ℂ] E}

theorem comp (ht : PreservesTime U T) (hr : PreservesTime U R) :
    PreservesTime U (T.comp R) := by
  intro t x
  rw [ContinuousLinearMap.comp_apply, hr, ht, ContinuousLinearMap.comp_apply]

theorem preserves_energy (ht : PreservesTime U T) {x : E} (hx : x ∈ U.generatorDomain) :
    T x ∈ U.generatorDomain ∧ energy U (T x) = T (energy U x) := by
  have hd := (T.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (hasDerivAt_energy U hx)
  change HasDerivAt (fun t => T (U.U t x)) (T (Complex.I • energy U x)) 0 at hd
  simp only [ht _ _, map_smul] at hd
  exact energy_derivative_eq U hd

theorem map_window (ht : PreservesTime U T) {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ) (x : E) :
    T (window U f h x) = window U f h (T x) := by
  unfold window
  rw [← T.integral_comp_comm (integrable_window U hf hc h x)]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
  change T (f s • U.U (h * s) x) = f s • U.U (h * s) (T x)
  rw [← ht]
  exact (T.restrictScalars ℝ).map_smul _ _

end PreservesTime

/-- The three future translations need not be the axes used in the
local heat-tail estimate. -/
structure Frame (U : OneParameterUnitaryGroup E) where
  first : TubeAxis E
  second : TubeAxis E
  third : TubeAxis E
  time₁ : ∀ t : ℝ, PreservesTime U (first.act t)
  time₂ : ∀ t : ℝ, PreservesTime U (second.act t)
  time₃ : ∀ t : ℝ, PreservesTime U (third.act t)

namespace Frame

variable (W : Frame U)

def move (a b c : ℝ) : E →L[ℂ] E :=
  (W.first.act a).comp ((W.second.act b).comp (W.third.act c))

theorem preserves (a b c : ℝ) : PreservesTime U (W.move a b c) :=
  (W.time₁ a).comp ((W.time₂ b).comp (W.time₃ c))

theorem contract (a b c : ℝ) (x : E) : ‖W.move a b c x‖ ≤ ‖x‖ :=
  (W.first.contract (by simp : 0 ≤ (a : ℂ).im) _).trans
    ((W.second.contract (by simp : 0 ≤ (b : ℂ).im) _).trans
      (W.third.contract (by simp : 0 ≤ (c : ℂ).im) x))

/-- Uniform control on each compact real translation box. -/
def LocalTail (P : Resolution M) (x : E) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ a ∈ Ioo (-R) R, ∀ b ∈ Ioo (-R) R, ∀ c ∈ Ioo (-R) R,
    P.Tail A (W.move a b c x)

/-- An open real box of translations into the commutant orbit. -/
def LocalOrbit (L : ComplexAction M) (x : E) : Prop :=
  ∃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ, a₀ < a₁ ∧ b₀ < b₁ ∧ c₀ < c₁ ∧
    ∀ a ∈ Ioo a₀ a₁, ∀ b ∈ Ioo b₀ b₁, ∀ c ∈ Ioo c₀ c₁, W.move a b c x ∈ L.orbit

variable {W} {x : E}

theorem LocalTail.differentiable (h : W.LocalTail P x) (a b c : ℝ) :
    M.DifferentiableVector (W.move a b c x) := by
  let R := |a| + |b| + |c| + 1
  obtain ⟨A, ha⟩ := h R (by unfold R; positivity)
  have hu (t : ℝ) (ht : |t| < R) : t ∈ Ioo (-R) R := abs_lt.mp ht
  exact (ha a (hu _ (by unfold R; linarith [abs_nonneg b, abs_nonneg c]))
    b (hu _ (by unfold R; linarith [abs_nonneg a, abs_nonneg c]))
    c (hu _ (by unfold R; linarith [abs_nonneg a, abs_nonneg b]))).graph.1

end Frame
end UniqueCFT.Diamond.Domain
end
