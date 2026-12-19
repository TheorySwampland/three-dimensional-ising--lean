module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
public import StressTensor.IsingIII.Score.Transport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The covariance of two magnetic pairs is bounded above by the two
cross pairings. This also covers the diagonal of a finite covariance
matrix, where both test functions are repeated. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open StressTensor.Shear.Fusion (transport transport_apply)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}

/-- A nonnegative compact unit mass test, in the original magnetic units. -/
structure Window (f : RealTest) : Prop where
  compact : HasCompactSupport (f : Point 2 → ℝ)
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1

/-- The covariance of two products of smeared fields. -/
def gram (μ : FieldLaw) (f g u w : RealTest) : ℝ :=
  mixedMoment μ ![f, g, u, w] - mixedMoment μ ![f, g] * mixedMoment μ ![u, w]

/-- The pairings with a leg crossing from one product to the other. -/
def crossing (μ : FieldLaw) (f g u w : RealTest) : ℝ :=
  mixedMoment μ ![f, u] * mixedMoment μ ![g, w] +
  mixedMoment μ ![f, w] * mixedMoment μ ![g, u]

theorem gram_le_crossing (h : HasNegativeFourthCumulants μ)
    {f g u w : RealTest} (hf : f ≠ 0 ∧ ∀ x, 0 ≤ f x) (hg : g ≠ 0 ∧ ∀ x, 0 ≤ g x)
    (hu : u ≠ 0 ∧ ∀ x, 0 ≤ u x) (hw : w ≠ 0 ∧ ∀ x, 0 ≤ w x) :
    gram μ f g u w ≤ crossing μ f g u w := by
  have h₄ := h ![f, g, u, w] (by
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hu
    · exact hw)
  have he : gram μ f g u w - crossing μ f g u w =
      centeredFourthCumulant μ.toMeasure (fun i ω => ω (![f, g, u, w] i)) := by
    simp only [gram, crossing, centeredFourthCumulant, wickSum, mixedMoment,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ![f, g, u, w] (2 : Fin 4) = u from rfl,
      show ![f, g, u, w] (3 : Fin 4) = w from rfl]
    ring
  exact sub_nonpos.mp (he.trans_le h₄.le)

theorem Window.positive {f : RealTest} (hf : Window f) (p : Point 2) {s : ℝ}
    (hs : 0 < s) : transport p hs f ≠ 0 ∧ ∀ x, 0 ≤ transport p hs f x := by
  constructor
  · intro he
    have hz : ∀ x, f x = 0 := by
      intro x
      have hzero : transport p hs f (s • x + p) = 0 := by rw [he]; rfl
      rw [transport_apply, add_sub_cancel_right, inv_smul_smul₀ hs.ne'] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (by positivity)
    have hm := hf.mass
    simp [hz] at hm
  intro y
  rw [transport_apply]
  exact mul_nonneg (by positivity) (hf.nonneg _)

theorem gram_transport_bound (h : IsMagneticCFTLimit ν z μ R Δ)
    {f g : RealTest} (hf : Window f) (hg : Window g)
    (p q : Point 2) {s : ℝ} (hs : 0 < s) :
    gram μ (transport p hs f) (transport p hs g)
      (transport q hs f) (transport q hs g) ≤
    crossing μ (transport p hs f) (transport p hs g)
      (transport q hs f) (transport q hs g) :=
  gram_le_crossing h.2.1.negative (hf.positive p hs) (hg.positive p hs)
    (hf.positive q hs) (hg.positive q hs)

/-- The scaled diagonal is uniformly bounded by a single fixed number. -/
theorem gram_diagonal (h : IsMagneticCFTLimit ν z μ R Δ) {f g : RealTest}
    (hf : Window f) (hg : Window g) (p : Point 2) {s : ℝ} (hs : 0 < s) :
    (s ^ (2 * Δ)) ^ 2 * gram μ (transport p hs f) (transport p hs g)
      (transport p hs f) (transport p hs g) ≤ crossing μ f g f g := by
  refine (mul_le_mul_of_nonneg_left (gram_transport_bound h hf hg p p hs)
    (sq_nonneg _)).trans_eq ?_
  have he (a b c : ℝ) : a ^ 2 * (b * c) = (a * b) * (a * c) := by ring
  simp only [crossing, mul_add, he, pair_transport h p hs]

end StressTensor.IsingIII.Score
end
