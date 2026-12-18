module

public import StressTensor.Affine.Translation.Mixed
public import StressTensor.Affine.Translation.WindowRate
public import StressTensor.Affine.Norm.Main

/-! Translation estimates for the original finite Ising observation.
All score moments, including the mismatched masks, follow from the
critical-state hypotheses. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (Tensor)
open UniqueCFT.Report.Response (arm size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem exists_test_power (ν : CriticalState) {d : ℝ} (hd : 0 < d) (L : ℕ) :
    TestPower ν d L :=
  test_power ν hd L (Norm.translation_bound ν hd)

theorem exists_mean_score_power (ν : CriticalState) {d : ℝ} (hd : 0 < d) (L : ℕ) :
    Power ν d L :=
  (exists_test_power ν hd L).mean

theorem exists_displacement (ν : CriticalState) (A : Tensor) : Displacement ν A :=
  displacement ν A (Norm.translation_bound ν (by norm_num))

theorem exists_window_power (ν : CriticalState) (m : ℕ) :
    ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s ≤ n → (n:ℝ)/s ≤ (s:ℝ)^η →
        ∀ (o : Site) (A : Finset (Label (box n) s o)) (e : Fin 3)
          (B : ℝ) (v : Fin m → Site → ℝ), 0 < B →
          (∀ i, ∀ x ∈ box n, |v i x| ≤ B) →
          (∀ i, ∀ x ∈ box n, ∀ y ∈ box n, |v i x - v i y| ≤ B * (latticeRadius (x-y):ℝ) / s) →
          |∫ σ, ∫ w, score ν (box n) (strength ν s) (translation s e) 0
            (report (box n) (strength ν s) (visible (box n) (label (box n) s o) A) σ w) *
            Ward.observed (box n) (strength ν s) v σ w ∂Ward.noise (box n) ∂ν.val.toMeasure| ≤
              C * (s:ℝ)^(-κ) * (B*(n:ℝ)^3*arm ν n)^m :=
  window_power ν m (Norm.translation_bound ν (by norm_num))

theorem exists_unweighted_power (ν : CriticalState) :
    ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s ≤ n → (n:ℝ)/s ≤ (s:ℝ)^η →
        ∀ (o : Site) (A : Finset (Label (box n) s o)) (e : Fin 3),
          size ν (meanScore ν (box n) (strength ν s) (translation s e) 0
            (visible (box n) (label (box n) s o) A)) ≤ C * (s:ℝ)^(-κ) :=
  unweighted_power ν (Norm.translation_bound ν (by norm_num))

end StressTensor.Affine.Translation
end
