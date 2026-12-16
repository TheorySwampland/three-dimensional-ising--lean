module

public import UniqueCFT.Model.TrialRows
public import UniqueCFT.Model.TrialHeight

/-!
# A conformal tangent on every critical lattice

The normalization probe and the critical state are arbitrary. The
magnetic law, its reconstruction and both symmetries are realized on
one sequence, chosen using the original lattice contact readings.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Real GNS.Spectrum Entropy.Pulse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {R : WightmanFamily 2} {t : ℕ → ℝ} {α x y : ℝ}

theorem BalancedTangent.magnetic_heights (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2) :
    Magnetic.WindowHeights h.field hR := by
  have hs := h.trial_rows hR hα ha
  exact h.window_heights hR hα ha hs (GNS.completed_diskLaw h.field hR hs)

theorem BalancedTangent.fixed (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (ha : α < 1/2) : IsFixedTangent p μ := by
  obtain ⟨_,_,hR⟩ := h.quantum
  exact fixed_of_diamond_heights h.field hR.reconstruction
    (h.magnetic_heights hR.reconstruction hα ha)

/-- A non-Gaussian conformal limit with a strict anomalous dimension.
The sequence is allowed to depend on the normalization probe. -/
theorem exists_conformal_tangent (ν : CriticalState) (p : NormalizationTest) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
      IsSubsequentialScalingLimit ν p a μ ∧ IsSubsequentialQFTLimit ν μ ∧
      IsNonGaussianQuantumField μ R ∧ IsConformalField μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 := by
  obtain ⟨t,μ,_,_,h⟩ := exists_balanced_tangent ν p (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨hq,R,hR⟩ := h.quantum
  have hh := h.magnetic_heights hR.reconstruction (by norm_num) (by norm_num)
  obtain ⟨_,Δ,hc,hd⟩ := conformal_of_diamond_heights h.field hR.reconstruction hh
  exact ⟨_,μ,R,Δ,h.field,hq,hR,hc,hd⟩

end UniqueCFT
end
