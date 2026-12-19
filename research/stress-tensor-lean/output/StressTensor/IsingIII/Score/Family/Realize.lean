module

public import StressTensor.IsingIII.Score.Family.Limit
public import StressTensor.IsingIII.Score.Laplace.Row
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Positivity

/-! The linear Laplace bound follows from the two absolute row bounds.
Combine it with the covariance calculation on the continuum field and
then on all sufficiently fine lattices, using the same finite family. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}
variable {m : ℕ} {F G : Fin m → RealTest} {c B : ℝ}

/-- Bounds for the continuum magnetic readings. -/
theorem GoodFamily.field_control (hg : GoodFamily μ Δ v c B F G)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hB : 0 < B) (hm : 0 < m) :
    Controlled μ.toMeasure (fun i => fieldRead (F i)) (fun i => fieldRead (G i)) B := by
  have hmF (f : RealTest) : Measurable (fieldRead f) := (continuous_eval_const f).measurable
  have hi (f : RealTest) : Integrable (fun φ => fieldRead f φ ^ 2) μ.toMeasure := by
    simpa [fieldRead, sq] using (pair_memLp h f f).integrable (by norm_num)
  have hf := row_field hg.row_left
  have hG := row_field hg.row_right
  exact controlled_of_covariance hm (fun _ => hmF _) (fun _ => hmF _) hf hG
    (field_linear h hg.left hB hf) (field_linear h hg.right hB hG)
    (fun _ => hi _) (fun _ => hi _) (fun i => pair_memLp h (F i) (G i)) hg.field_covariance

/-- The slack of one in the row and covariance bounds allows the mesh
threshold to depend on the fixed family. The bound itself stays uniform. -/
theorem GoodFamily.mesh_control (hg : GoodFamily μ Δ v c B F G)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hB : 0 < B) (hm : 0 < m) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Controlled ν.val.toMeasure
      (fun i => meshRead z a (F i)) (fun i => meshRead z a (G i)) (B + 1) := by
  have hB' : 0 < B + 1 := by positivity
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, MemLp (meshPair z a (F i) (G i)) 2 ν.val.toMeasure :=
    eventually_all.mpr fun i => mesh_memLp h (F i) (G i)
  filter_upwards [row_mesh h hg.row_left, row_mesh h hg.row_right, hg.mesh_covariance h hm,
    hp, self_mem_nhdsWithin] with a hf hG hcov hpair ha
  change 0 < a at ha
  have hc (f : RealTest) : Continuous (meshRead z a f) :=
    continuous_const.mul ((continuous_eval_const f).comp (continuous_rawMagnetization ha))
  have hi (f : RealTest) : Integrable (fun σ => meshRead z a f σ ^ 2) ν.val.toMeasure :=
    ((hc f).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact controlled_of_covariance hm (fun _ => (hc _).measurable) (fun _ => (hc _).measurable)
    hf hG (mesh_linear ν z ha hg.left hB' hf) (mesh_linear ν z ha hg.right hB' hG)
    (fun _ => hi _) (fun _ => hi _) hpair hcov

end StressTensor.IsingIII.Score
end
