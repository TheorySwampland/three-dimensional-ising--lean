module

public import UniqueCFT.Entropy.Contact.Represent
public import UniqueCFT.Lattice.ContactTransfer.Actual
public import UniqueCFT.Lattice.Strip.Window.OuterPanel

/-! Move the two families of trials to the same vacuum representation.
Equality of represented algebras is required only on open regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Planar PulseWord.Algebra Metric Set

variable {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Ω : H} {Ω' : K} {A B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {T : Set ℂ → VonNeumannAlgebra K} {N : ℕ → ℝ}
    (e : H ≃ₗᵢ[ℂ] K)

namespace StripWindow
variable {P : ℕ → Pair}

theorem Recovers.transport (h : Recovers P Ω A B) :
    Recovers P (e Ω) (represent e A) (represent e B) := by
  intro φ hφ b
  obtain ⟨ψ,m,hψ,hm,hi⟩ := h φ hφ b
  exact ⟨ψ,m,hψ,hm,hi.transport e⟩

theorem Locates.transport (h : Locates P Ω A B) :
    Locates P (e Ω) (represent e A) (represent e B) := by
  intro φ hφ b
  obtain ⟨ψ,m,hψ,hm,ho⟩ := h φ hφ b
  exact ⟨ψ,m,hψ,hm,ho.transport e⟩

theorem Trials.transport (h : Trials Ω M N) (hΩ : e Ω = Ω')
    (he : ∀ U, IsOpen U → T U = represent e (M U)) : Trials Ω' T N where
  unit := by rw [← hΩ,e.norm_map,h.unit]
  inner ω hω p q hpq := by
    rw [← hΩ,he _ (p.left_open _),he _ (p.right_open _)]
    exact (h.inner ω hω hpq).transport e
  outer ω hω p q hpq := by
    rw [← hΩ,he _ (q.left_open _),he _ (q.right_open _)]
    exact (h.outer ω hω hpq).transport e

end StripWindow

namespace ContactTransfer

theorem WindowTrials.transport (h : WindowTrials Ω M N) (hΩ : e Ω = Ω')
    (he : ∀ U, IsOpen U → T U = represent e (M U)) : WindowTrials Ω' T N where
  inner r R s hr hs := by
    rw [← hΩ,he _ isOpen_ball,he _ hr.open_set]
    exact (h.inner hr hs).mono fun _ hi => hi.transport e
  outer r R s t Q hr hs ht hi hQ := by
    rw [← hΩ,he _ isOpen_ball,he _ hQ.open_set]
    exact (h.outer hr hs ht hi hQ).mono fun _ ho => ho.transport e
  joint r u v L R s hr hu hv ha hl ho hs := by
    rw [← hΩ,he _ isOpen_ball,he _ hl,he _ ho,← represent_join]
    exact (h.joint hr hu hv ha hl ho hs).mono fun _ hi => hi.transport e

end ContactTransfer
end UniqueCFT
end
