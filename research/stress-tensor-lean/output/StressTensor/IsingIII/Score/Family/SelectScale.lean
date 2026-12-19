module

public import StressTensor.IsingIII.Score.Family.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Scale every magnetic probe by its conformal weight. The two-point
moment and Ward response acquire two factors and the covariance four. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open StressTensor.Shear.Fusion (transport)

theorem wardTest_smul (Δ : ℝ) (v : Fin 3 → RealTest) (r : ℝ) (f : RealTest) :
    wardTest Δ v (r • f) = r • wardTest Δ v f := by
  simp only [wardTest, divergence, partialTest, map_smul, smul_add, smul_neg, Finset.smul_sum]
  rw [smul_comm (Δ / 3) r]

private theorem moment_smul (μ : FieldLaw) (r : ℝ) {m : ℕ} (f : Fin m → RealTest) :
    mixedMoment μ (fun i => r • f i) = r ^ m * mixedMoment μ f := by
  simp only [mixedMoment, map_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_const_mul]

theorem pair_smul (μ : FieldLaw) (r : ℝ) (f g : RealTest) :
    mixedMoment μ ![r • f, r • g] = r ^ 2 * mixedMoment μ ![f, g] := by
  rw [← moment_smul]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem response_smul (μ : FieldLaw) (Δ : ℝ) (v : Fin 3 → RealTest) (r : ℝ) (f g : RealTest) :
    response μ Δ v (r • f) (r • g) = r ^ 2 * response μ Δ v f g := by
  simp only [response, wardTest_smul, pair_smul, mul_add]

theorem gram_smul (μ : FieldLaw) (r : ℝ) (f g u w : RealTest) :
    gram μ (r • f) (r • g) (r • u) (r • w) = (r ^ 2) ^ 2 * gram μ f g u w := by
  have h₄ : mixedMoment μ ![r • f, r • g, r • u, r • w] =
      r ^ 4 * mixedMoment μ ![f, g, u, w] := by
    rw [← moment_smul]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [gram, gram, h₄, pair_smul, pair_smul]
  ring

/-- Transport a fixed window as a density and normalize the resulting
magnetic observable by the scaling dimension. -/
def normalizedProbe (Δ : ℝ) (p : Point 2) {s : ℝ} (hs : 0 < s) (f : RealTest) : RealTest :=
  s ^ Δ • transport p hs f

theorem Window.normalized {f : RealTest} (hf : Window f) (Δ : ℝ) (p : Point 2)
    {s : ℝ} (hs : 0 < s) : PositiveTest (normalizedProbe Δ p hs f) := by
  refine ⟨(transport_compact p hs hf.compact).smul_left (f := fun _ => s ^ Δ), ?_⟩
  intro x
  exact mul_nonneg (Real.rpow_pos_of_pos hs Δ).le ((hf.positive p hs).2 x)

private theorem scale_sq (Δ : ℝ) {s : ℝ} (hs : 0 < s) : (s ^ Δ) ^ 2 = s ^ (2 * Δ) := by
  rw [two_mul, Real.rpow_add hs, sq]

variable (μ : FieldLaw) (Δ : ℝ) (p q : Point 2) {s : ℝ} (hs : 0 < s) (f g : RealTest)

theorem normalized_pair :
    mixedMoment μ ![normalizedProbe Δ p hs f, normalizedProbe Δ q hs g] =
      s ^ (2 * Δ) * mixedMoment μ ![transport p hs f, transport q hs g] := by
  rw [normalizedProbe, normalizedProbe, pair_smul, scale_sq Δ hs]

theorem normalized_response (v : Fin 3 → RealTest) :
    response μ Δ v (normalizedProbe Δ p hs f) (normalizedProbe Δ p hs g) =
      s ^ (2 * Δ) * response μ Δ v (transport p hs f) (transport p hs g) := by
  rw [normalizedProbe, normalizedProbe, response_smul, scale_sq Δ hs]

theorem normalized_gram :
    gram μ (normalizedProbe Δ p hs f) (normalizedProbe Δ p hs g)
      (normalizedProbe Δ q hs f) (normalizedProbe Δ q hs g) =
        (s ^ (2 * Δ)) ^ 2 *
          gram μ (transport p hs f) (transport p hs g) (transport q hs f) (transport q hs g) := by
  simp only [normalizedProbe, gram_smul, scale_sq Δ hs]

end StressTensor.IsingIII.Score
end
