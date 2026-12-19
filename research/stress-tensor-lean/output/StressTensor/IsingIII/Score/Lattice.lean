module

public import StressTensor.IsingIII.Score.Test
public import StressTensor.IsingIII.Score.Mesh
public import StressTensor.IsingIII.Score.Quadratic

/-! For any fixed moment budget, the strict inequality on finitely many
magnetic pairs persists at every sufficiently fine positive mesh. -/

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

theorem mesh_gram (h : IsMagneticCFTLimit ν z μ R Δ) (f g u w : RealTest) :
    Tendsto (fun a =>
      (∫ σ, meshPair z a f g σ * meshPair z a u w σ ∂ν.val.toMeasure) -
        (∫ σ, meshPair z a f g σ ∂ν.val.toMeasure) *
          (∫ σ, meshPair z a u w σ ∂ν.val.toMeasure))
      (𝓝[>] (0 : ℝ)) (𝓝 (gram μ f g u w)) :=
  (mesh_four h f g u w).sub ((mesh_two h f g).mul (mesh_two h u w))

/-- No uniformity in the magnetic test functions is required of the
proposed representative. The finite list depends on the bound alone. -/
theorem UnboundedResponse.diverges (hu : UnboundedResponse μ Δ v)
    (h : IsMagneticCFTLimit ν z μ R Δ) (Y : ℝ → SpinConfiguration → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), MemLp (Y a) 2 ν.val.toMeasure ∧
      (∫ σ, Y a σ ∂ν.val.toMeasure) = 0)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Y a σ * meshPair z a f g σ ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    Tendsto (fun a => ∫ σ, (Y a σ) ^ 2 ∂ν.val.toMeasure) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨m, F, G, α, hc, hl⟩ := hu (max M 0) (le_max_right _ _)
  let X (a : ℝ) (i : Fin m) := meshPair z a (F i) (G i)
  let Q (a : ℝ) := ∑ i, ∑ j, α ^ 2 *
    ((∫ σ, X a i σ * X a j σ ∂ν.val.toMeasure) -
     (∫ σ, X a i σ ∂ν.val.toMeasure) * (∫ σ, X a j σ ∂ν.val.toMeasure))
  let W (a : ℝ) := ∑ i, α * (∫ σ, Y a σ * X a i σ ∂ν.val.toMeasure)
  have hQ : Tendsto Q (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i, ∑ j, α ^ 2 * gram μ (F i) (G i) (F j) (G j))) := by
    unfold Q
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (mesh_gram h (F i) (G i) (F j) (G j)).const_mul _
  have hW : Tendsto W (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i, α * response μ Δ v (F i) (G i))) := by
    unfold W
    exact tendsto_finsetSum _ fun i _ => (hw _ _ (hc i)).const_mul _
  have hX : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, MemLp (X a i) 2 ν.val.toMeasure :=
    eventually_all.mpr fun i => mesh_memLp h (F i) (G i)
  have he := (hQ.const_mul (max M 0)).eventually_lt (hW.pow 2) hl
  filter_upwards [hY, hX, he] with a hYa hXa hea
  have hbound : W a ^ 2 ≤ (∫ σ, (Y a σ) ^ 2 ∂ν.val.toMeasure) * Q a :=
    family_cs ν.val.toMeasure (Y a) hYa.1 hYa.2 (X a) hXa α
  have hpos : 0 ≤ Q a := family_nonneg ν.val.toMeasure (X a) hXa α
  exact (le_max_left M 0).trans (lt_of_mul_lt_mul_right (hea.trans_le hbound) hpos).le

end StressTensor.IsingIII.Score
end
