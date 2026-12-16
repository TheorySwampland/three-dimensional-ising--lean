module

public import UniqueCFT.Observation.Collision.Box

/-! Window estimates are unaffected by changing a representative on
null sets. In particular the spins may be set to zero away from the
region on which the finite sampler agrees with the lattice grid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory Overlap

variable {B Ω X : Type*} [MeasurableSpace B] [MeasurableSpace Ω] [MeasurableSpace X]
    {ρ : Measure B} {p : B → Ω → ℝ} {ξ η : Ω → X → ℝ} {μ : Measure X}
    {γ c K w : ℝ} {N : ℕ}

theorem Window.congr (hw : Window ρ p ξ γ c K μ w) (h : ∀ σ, ξ σ =ᵐ[μ] η σ) :
    Window ρ p η γ c K μ w := by
  have he (s t : Ω) : (fun y => ξ s y * ξ t y) =ᵐ[μ] fun y => η s y * η t y :=
    (h s).mul (h t)
  refine ⟨hw.pos, fun s t => (hw.integrable s t).congr (he s t), ?_⟩
  have hval (s t : Ω) : windowProduct μ η s t = windowProduct μ ξ s t :=
    (integral_congr_ae (he s t)).symm
  simp_rw [hval]
  exact hw.moment

theorem Geometry.Windows.congr [PseudoMetricSpace X] {g : Geometry}
    (hw : g.Windows ρ p ξ μ c K N) (h : ∀ σ, ξ σ =ᵐ[μ] η σ) :
    g.Windows ρ p η μ c K N := by
  intro b z near inst
  exact (hw b z near).congr (fun σ => ae_restrict_of_ae (h σ))

end UniqueCFT.Observation.Collision
end
