module

public import UniqueCFT.Conformal.Magnetic.Power
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
public import UniqueCFT.Conformal.Modular.Tomita

/-! The local flow uses the same parametrization as the modular
energy. All applications take place at a standard algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Geometry.Wedge Filter UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def localFlow (Ω : E) (P : ℝ → VonNeumannAlgebra E) (h t : ℝ) : Motion E :=
  boostAt Ω (P h) (Real.exp t)

variable {Ω : E} {P : ℝ → VonNeumannAlgebra E} {h : ℝ}

theorem localFlow_eq (hp : StandardAt (P h) Ω) (t : ℝ) :
    localFlow Ω P h t = unitary (standard hp.1 hp.2) t := by
  rw [localFlow, boostAt_eq hp, Real.log_exp]

theorem localFlow_vacuum (hp : StandardAt (P h) Ω) (t : ℝ) :
    localFlow Ω P h t Ω = Ω := by
  rw [localFlow_eq hp, unitary_vacuum]

theorem localFlow_add (hp : StandardAt (P h) Ω) (t s : ℝ) (x : E) :
    localFlow Ω P h (t+s) x = localFlow Ω P h t (localFlow Ω P h s x) := by
  simp only [localFlow_eq hp, unitary_add]
  rfl

theorem localFlow_mem (hp : StandardAt (P h) Ω) {A : E →L[ℂ] E}
    (ha : A ∈ P h) (t : ℝ) :
    (localFlow Ω P h t).conjStarAlgEquiv A ∈ P h := by
  have he : conjugate (localFlow Ω P h t) (P h) = P h := by
    rw [localFlow_eq hp, automorphism]
  have hi : (localFlow Ω P h t).conjStarAlgEquiv A ∈ conjugate (localFlow Ω P h t) (P h) :=
    mem_conjugate.mpr (by rw [StarAlgEquiv.symm_apply_apply]; exact ha)
  exact he ▸ hi

theorem powers_of_localFlow {v : ℝ → E} {g : ℝ → ℝ} {W : ℝ → ℕ → E}
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (P h) Ω)
    (hz : ∀ᶠ h : ℝ in 𝓝[>] 0, W h 0 = v h)
    (hd : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : ℕ,
      HasDerivAt (fun t => localFlow Ω P h t (W h j)) (W h (j+1)) 0)
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ‖W h j‖ ≤ C * g h) :
    Powers (localFlow Ω P) v g W :=
  ⟨hz, hp.mono fun _ hs => localFlow_add hs, hd, hb⟩

end UniqueCFT.Magnetic
end
