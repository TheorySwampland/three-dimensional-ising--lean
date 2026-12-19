module

public import StressTensor.IsingIII.Score.Family.SelectBound
import StressTensor.IsingIII.Strain.Main

/-! Select one finite array of two fixed profile shapes for each prescribed
number of centers. The response floor and both second-moment controls are
chosen before the number of centers and the common resolution. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}

/-- Every nonzero compact displacement is detected uniformly by arrays of
arbitrary positive size with bounded absolute rows and linear covariance. -/
theorem exists_family (h : IsMagneticCFTLimit ν z μ R Δ) (hv : IsCompactFamily v)
    (hn : v ≠ 0) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ m : ℕ, 0 < m →
      ∃ F G : Fin m → RealTest, GoodFamily μ Δ v c B F G := by
  obtain ⟨f, g, d, c, hc, hd, hcomp, hf0, hg0, hfm, hgm, hfg, hw⟩ :=
    Strain.exists_windows h hv hn
  have hf : Window f := ⟨hcomp 0, hf0, hfm⟩
  have hg : Window g := ⟨hcomp 1, hg0, hgm⟩
  let B := max |mixedMoment μ ![f, f]| (max |mixedMoment μ ![g, g]| (crossing μ f g f g))
  have hF : |mixedMoment μ ![f, f]| ≤ B := le_max_left _ _
  have hG : |mixedMoment μ ![g, g]| ≤ B := le_max_of_le_right (le_max_left _ _)
  have hC : crossing μ f g f g ≤ B := le_max_of_le_right (le_max_right _ _)
  have hB : 0 ≤ B := (abs_nonneg _).trans hF
  refine ⟨c * mixedMoment μ ![f, g], B + 1, mul_pos hc hfg, add_pos_of_nonneg_of_pos hB one_pos,
    fun m hm => ?_⟩
  obtain ⟨p, hp, hresp⟩ := hw m
  obtain ⟨s, hleft, hright, hcov, hlower⟩ :=
    ((normalized_rows h hf hp hm).and ((normalized_rows h hg hp hm).and
      ((normalized_covariance h hf hg hp hm).and (normalized_lower h hd hm hresp)))).exists
  exact ⟨fun i => normalizedProbe Δ (p i) s.property f,
    fun i => normalizedProbe Δ (p i) s.property g,
    ⟨fun i => hf.normalized Δ (p i) s.property, fun i => hg.normalized Δ (p i) s.property,
      fun i => (hleft i).trans (add_le_add hF le_rfl),
      fun i => (hright i).trans (add_le_add hG le_rfl),
      hcov.trans (mul_le_mul_of_nonneg_left (add_le_add hC le_rfl) (Nat.cast_nonneg _)),
      hlower⟩⟩

end StressTensor.IsingIII.Score
end
