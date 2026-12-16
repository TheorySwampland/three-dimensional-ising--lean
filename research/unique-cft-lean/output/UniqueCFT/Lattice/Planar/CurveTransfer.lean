module

public import UniqueCFT.Lattice.Planar.Curve
public import UniqueCFT.Lattice.Planar.Physical

/-! Transfer the rectifiable-seam property through a common unitary
identification on disks. In particular it applies to all horizontal
sections in the vacuum representation, including unbounded ones. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Narrow Geometry.Wedge Geometry.Pulse Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {N : Net H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {A Γ : Set ℂ} {T : VonNeumannAlgebra H}

include hμ hd

/-- Only the portion of the seam in each bounded reference window
needs a finite-variation cover. -/
theorem develop_local_curve (hΓ : ∀ i : Patch, CurveCover (i.window ∩ Γ)) (ho : IsOpen A)
    (h : ∀ z ∈ A \ Γ, ∃ d : ℝ, 0 < d ∧ N.alg (develop (ball z d)) ≤ T) :
    N.alg (develop A) ≤ T := by
  rw [← planeNet_open N ho, D.represent_planeNet_eq (ν := ν) hμ e hd, Function.comp_apply,
    D.openNet_eq ho, represent_le]
  apply D.net_le_of_local_curve (locallyGenerated (ν := ν) hμ) hΓ
  intro z hz
  obtain ⟨d, hpos, hle⟩ := h z hz
  rw [hd z d hpos] at hle
  exact ⟨d, hpos, (represent_le e).mp hle⟩

theorem develop_curve (hΓ : CurveCover Γ) (ho : IsOpen A)
    (h : ∀ z ∈ A \ Γ, ∃ d : ℝ, 0 < d ∧ N.alg (develop (ball z d)) ≤ T) :
    N.alg (develop A) ≤ T :=
  D.develop_local_curve (ν := ν) hμ e hd (fun _ => hΓ.mono inter_subset_right) ho h

theorem plane_curve (hΓ : CurveCover Γ) :
    ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A → ∀ T : VonNeumannAlgebra H,
      (∀ z ∈ A \ Γ, ∃ d : ℝ, 0 < d ∧ ball z d ⊆ A ∧ planeNet N (ball z d) ≤ T) →
        planeNet N A ≤ T := by
  intro A ho _ T h
  rw [planeNet_open N ho]
  apply D.develop_curve (ν := ν) hμ e hd hΓ ho
  intro z hz
  obtain ⟨d, hd, _, he⟩ := h z hz
  rw [planeNet_open N isOpen_ball] at he
  exact ⟨d, hd, he⟩

end UniqueCFT.Entropy.Planar.Records
end
