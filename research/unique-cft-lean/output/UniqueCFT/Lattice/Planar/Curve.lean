module

public import UniqueCFT.Lattice.Planar.CurveClosure
public import UniqueCFT.Lattice.Planar.Seam

/-! The local algebra can be generated away from an arbitrary set
covered by a curve of finite variation. Finite unions of straight edges
and isolated vertices are included. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling Narrow Set Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) {Γ A : Set ℂ} {T : VonNeumannAlgebra (Space globalGerm μ.toMeasure)}

/-- It suffices to cover the points outside the given exceptional set.
The radius of each disk and the containing algebra may be chosen before
the compact enlargement of the seam. -/
theorem net_le_of_local_curve (hgen : LocallyGenerated μ)
    (hΓ : ∀ i : Patch, CurveCover (i.window ∩ Γ))
    (h : ∀ z ∈ A \ Γ, ∃ d : ℝ, 0 < d ∧ D.net (ball z d) ≤ T) :
    D.net A ≤ T := by
  let S := {j | D.system.stage j ≤ T}
  have hs := D.split_of_generation hgen
  apply D.system.net_le.mpr
  intro i hi
  obtain ⟨K, hK, hcov, hsub⟩ := (hΓ i).compact_extension
  have hf : D.system.Fine (i.window \ K) S := by
    intro z hz
    obtain ⟨d, hd, he⟩ := h z ⟨hi (subset_closure hz.1), fun hm => hz.2 (hsub ⟨hz.1, hm⟩)⟩
    exact ⟨d, hd, fun j hj => (D.system.stage_le (i := j) hj).trans he⟩
  have hc : D.system.Fine (i.core \ K) S :=
    fun z hz => hf z ⟨i.inside hz.1, hz.2⟩
  exact D.system.stage_le_of_classical hs D.reference i S
    (D.generate_of_fine hgen hcov i S hf) (D.remove_of_cut hs hgen hK hcov i S hc)
    (fun _ h => h)

theorem net_le_of_curve (hgen : LocallyGenerated μ) (hΓ : CurveCover Γ)
    (h : ∀ z ∈ A \ Γ, ∃ d : ℝ, 0 < d ∧ D.net (ball z d) ≤ T) :
    D.net A ≤ T :=
  D.net_le_of_local_curve hgen (fun _ => hΓ.mono inter_subset_right) h

/-- General seam-removal form for a bounded open planar slice. -/
theorem curveCover_of_limit (hμ : IsSubsequentialScalingLimit ν p a μ) (hΓ : CurveCover Γ) :
    ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A →
      ∀ T : VonNeumannAlgebra (Space globalGerm μ.toMeasure),
      (∀ z ∈ A \ Γ, ∃ d : ℝ, 0 < d ∧ ball z d ⊆ A ∧ D.net (ball z d) ≤ T) → D.net A ≤ T := by
  intro A _ _ T h
  apply D.net_le_of_curve (locallyGenerated (ν := ν) hμ) hΓ
  intro z hz
  obtain ⟨d, hd, _, ht⟩ := h z hz
  exact ⟨d, hd, ht⟩

end UniqueCFT.Entropy.Planar.Records
end
