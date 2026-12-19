module

public import StressTensor.IsingIII.Score.Laplace.RowBound
public import StressTensor.IsingIII.Score.Laplace.Main
import NonzeroQFT.Magnetization

/-! Linear combinations of finitely many nonnegative compact tests.
The envelope is the combination with absolute coefficients. Its second
moment is bounded by the same row estimate in both probability spaces. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped Topology

private theorem compact_combination {m : ℕ} {F : Fin m → RealTest}
    (hf : ∀ i, PositiveTest (F i)) (u : Fin m → ℝ) (s : Finset (Fin m)) :
    HasCompactSupport (⇑(∑ i ∈ s, u i • F i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hf i).1.smul_left (f := fun _ => u i)).add ih

private theorem linear_of_envelope {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    (P : Ω → TemperedField)
    (hlap : ∀ {f g : RealTest}, HasCompactSupport (g : Point 2 → ℝ) →
      (∀ x, |f x| ≤ g x) →
      Integrable (fun ω => Real.exp (P ω f)) ρ ∧
        (∫ ω, Real.exp (P ω f) ∂ρ) ≤ 2 * Real.exp ((∫ ω, (P ω g) ^ 2 ∂ρ) / 2))
    {m : ℕ} {F : Fin m → RealTest} (hf : ∀ i, PositiveTest (F i))
    {B : ℝ} (hB : 0 < B) (hr : RowBound ρ (fun i ω => P ω (F i)) B)
    (hi : ∀ i j, Integrable (fun ω => P ω (F i) * P ω (F j)) ρ) :
    LinearBound ρ (fun i ω => P ω (F i)) B := by
  intro u
  have hfg (x : Point 2) : |(∑ i, u i • F i) x| ≤ (∑ i, |u i| • F i) x := by
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg ((hf i).2 x)]
  have hl := hlap (compact_combination hf (fun i => |u i|) Finset.univ) hfg
  simp only [map_sum, map_smul, smul_eq_mul] at hl
  refine ⟨hl.1, hl.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)⟩
  have hq := hr.square hi (fun i => |u i|)
  simp only [sq_abs] at hq
  exact (div_le_div_of_nonneg_right hq zero_le_two).trans
    (div_le_self (mul_nonneg hB.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) one_le_two)

/-- All directions in a finite family of continuum magnetic readings
satisfy the same exponential bound. -/
theorem field_linear {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    {m : ℕ} {F : Fin m → RealTest} (hf : ∀ i, PositiveTest (F i)) {B : ℝ}
    (hB : 0 < B) (hr : RowBound μ.toMeasure (fun i => fieldRead (F i)) B) :
    LinearBound μ.toMeasure (fun i => fieldRead (F i)) B := by
  refine linear_of_envelope id (fun hg hfg => envelope_laplace h hg hfg) hf hB hr ?_
  intro i j
  simpa [Fin.prod_univ_two] using (h.1.2 2 ![F i, F j]).1

/-- The corresponding bound on the original spin law holds at each
positive lattice spacing. -/
theorem mesh_linear (ν : CriticalState) (z : ℝ → NormalizationFactor) {a : ℝ} (ha : 0 < a)
    {m : ℕ} {F : Fin m → RealTest} (hf : ∀ i, PositiveTest (F i)) {B : ℝ}
    (hB : 0 < B) (hr : RowBound ν.val.toMeasure (fun i => meshRead z a (F i)) B) :
    LinearBound ν.val.toMeasure (fun i => meshRead z a (F i)) B := by
  let P (σ : SpinConfiguration) := (z a : ℝ) • rawMagnetization a σ
  have hc : Continuous P := (continuous_const_smul _).comp (continuous_rawMagnetization ha)
  refine linear_of_envelope P (fun hg hfg => mesh_envelope_laplace ν z ha hg hfg) hf hB hr ?_
  intro i j
  exact (((continuous_eval_const (F i)).comp hc).mul
    ((continuous_eval_const (F j)).comp hc)).integrable_of_hasCompactSupport (.of_compactSpace _)

end StressTensor.IsingIII.Score
end
