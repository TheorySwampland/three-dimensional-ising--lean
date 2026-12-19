module

public import StressTensor.IsingIII.Score.Family.Variance
public import StressTensor.IsingIII.Score.Continuum
public import StressTensor.IsingIII.Score.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer the second-moment controls for each fixed finite collection
of magnetic windows. The additive slack is independent of the family. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}
variable {m : ℕ} {F G : Fin m → RealTest} {c B : ℝ}

theorem GoodFamily.compact (hg : GoodFamily μ Δ v c B F G) (i : Fin m) :
    IsCompactFamily ![F i, G i] := by
  intro k
  fin_cases k
  · exact (hg.left i).1
  · exact (hg.right i).1

theorem row_field (hF : ∀ i, ∑ j, |mixedMoment μ ![F i, F j]| ≤ B) :
    RowBound μ.toMeasure (fun i => fieldRead (F i)) B := by
  simpa [RowBound, fieldRead, mixedMoment, Fin.prod_univ_two] using hF

theorem row_mesh (h : IsMagneticCFTLimit ν z μ R Δ)
    (hF : ∀ i, ∑ j, |mixedMoment μ ![F i, F j]| ≤ B) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), RowBound ν.val.toMeasure (fun i => meshRead z a (F i)) (B + 1) := by
  unfold RowBound
  apply eventually_all.mpr
  intro i
  have ht : Tendsto (fun a => ∑ j, |∫ σ, meshPair z a (F i) (F j) σ ∂ν.val.toMeasure|)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j, |mixedMoment μ ![F i, F j]|)) :=
    tendsto_finsetSum _ fun j _ => (mesh_two h (F i) (F j)).abs
  exact ht.eventually_le_const ((hF i).trans_lt (lt_add_one B))

theorem GoodFamily.field_covariance (hg : GoodFamily μ Δ v c B F G) :
    covarianceSum μ.toMeasure (fun i => fieldRead (F i)) (fun i => fieldRead (G i)) ≤
      (m : ℝ) * B := by
  simpa [covarianceSum, fieldRead, gram, mixedMoment, Fin.prod_univ_two,
    Fin.prod_univ_four, mul_assoc] using hg.covariance

theorem GoodFamily.mesh_covariance (hg : GoodFamily μ Δ v c B F G)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hm : 0 < m) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), covarianceSum ν.val.toMeasure
      (fun i => meshRead z a (F i)) (fun i => meshRead z a (G i)) ≤ (m : ℝ) * (B + 1) := by
  have ht : Tendsto (fun a => covarianceSum ν.val.toMeasure
      (fun i => meshRead z a (F i)) (fun i => meshRead z a (G i)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, ∑ j, gram μ (F i) (G i) (F j) (G j))) := by
    unfold covarianceSum
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact mesh_gram h (F i) (G i) (F j) (G j)
  exact ht.eventually_le_const (hg.covariance.trans_lt
    (mul_lt_mul_of_pos_left (lt_add_one B) (Nat.cast_pos.mpr hm)))

/-- A lower bound on the average response passes to every sufficiently
small mesh using only the separate mixed limits of the finitely many pairs. -/
theorem GoodFamily.mesh_lower (hg : GoodFamily μ Δ v c B F G) (hc : 0 < c)
    (Z : ℝ → SpinConfiguration → ℝ)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Z a σ * meshPair z a f g σ ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), c / 2 ≤
      |(m : ℝ)⁻¹ * ∑ i, ∫ σ, Z a σ * meshPair z a (F i) (G i) σ ∂ν.val.toMeasure| := by
  have ht := (tendsto_finsetSum Finset.univ
    (fun i _ => hw (F i) (G i) (hg.compact i))).const_mul (m : ℝ)⁻¹
  exact ht.abs.eventually_const_le ((half_lt_self hc).trans_le hg.lower)

end StressTensor.IsingIII.Score
end
