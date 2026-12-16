module

public import UniqueCFT.Entropy.Notch.Shape
public import UniqueCFT.Geometry.Pulse.Plane
import Mathlib.Tactic.Linarith

/-! Closing a one-sided gap with a strong spatial translation. Only
upper inclusion is needed on the larger region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {f : Profile} {O E : Set ℂ} {e : ℝ}

open Filter

variable {N : Net H} {T : Translation H} {A : VonNeumannAlgebra H}

/-- The spacetime net contains each equal-time observable in every
open neighborhood of its plane support. -/
def Compatible (M : Set ℂ → VonNeumannAlgebra H) (N : Net H) : Prop :=
  ∀ {U S}, IsOpen U → IsOpen S → plane '' U ⊆ S → M U ≤ N.alg S

theorem Compatible.upper_le (h : Compatible M N) (ht : T.Covariant N.alg)
    (hf : Roof f) (ha : ∀ e : ℝ, 0 < e → A ≤ M (upper f e))
    (S : Set Point) (ho : IsOpen S) (hs : upperSlice 1 f ⊆ S) :
    A ≤ N.alg S := by
  have h₀ : Tendsto (fun e : ℝ => (e,(0 : ℝ),e)) (𝓝[>] 0) (𝓝 (0 : Point)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk
      (continuous_const.prodMk continuous_id)).continuousAt
  intro B hb
  apply mem_of_strong _ (T.tendsto_act h₀ B)
  filter_upwards [self_mem_nhdsWithin] with e he
  apply (ht _ _ _).mp
  apply h (upper_open hf e) (isOpen_shifted ho _) _ (ha e he hb)
  rintro _ ⟨z,hz,rfl⟩
  apply hs
  refine ⟨by simp [plane],?_⟩
  change f (z.re + 0) < z.im + e
  rw [add_zero]
  exact sub_lt_iff_lt_add.mp hz

def Compatible.cut (h : Compatible M N) (ht : T.Covariant N.alg)
    (hf : Roof f) (ha : ∀ e : ℝ, 0 < e → A ≤ M (upper f e))
    (hb : A.commutant ≤ M (lower f)) :
    PlaneCut N.alg 1 f where
  above := A
  below := M (lower f)
  dual := hb
  above_le := h.upper_le ht hf ha
  below_le S ho hs := by
    apply h (lower_open hf) ho
    rintro _ ⟨z,hz,rfl⟩
    exact hs ⟨by simp [plane],hz⟩

end UniqueCFT.Entropy.Notch
end
