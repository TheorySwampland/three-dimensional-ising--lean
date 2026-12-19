module

public import StressTensor.IsingIII.Score.Power.Norm
public import StressTensor.IsingIII.Score.Family.Realize
public import StressTensor.IsingIII.Score.Family.Select
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Positivity

/-! One sequence of quadratic magnetic tests has a response bounded
away from zero and converges to zero in every finite Lᵖ. The iterated
filter on the lattice allows the mesh threshold to depend on the fixed
number and shape of the windows. -/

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

/-- The two lists of tests at each family size are chosen independently
of the exponent and of the original lattice spacing. -/
abbrev TestList := (m : ℕ) → Fin m → RealTest

def fieldAverage (μ : FieldLaw) (F G : TestList) (m : ℕ) : TemperedField → ℝ :=
  average μ.toMeasure (fun i => fieldRead (F m i)) (fun i => fieldRead (G m i))

def meshAverage (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (F G : TestList) (r : ℕ × ℝ) : SpinConfiguration → ℝ :=
  average ν.val.toMeasure (fun i => meshRead z r.2 (F r.1 i)) (fun i => meshRead z r.2 (G r.1 i))

/-- The real Lᵖ norm is used only where the function belongs to Lᵖ. -/
def VanishesInLp {Ω ι : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    (P : ι → Ω → ℝ) (l : Filter ι) (p : ℝ) : Prop :=
  (∀ᶠ i in l, MemLp (P i) (ENNReal.ofReal p) ρ) ∧
    Tendsto (fun i => lpNorm (P i) (ENNReal.ofReal p) ρ) l (𝓝 0)

/-- The lower bound on the response holds for every positive list size.
Both spaces use the same tests and center them by their own expectations. -/
theorem exists_vanishing_tests (h : IsMagneticCFTLimit ν z μ R Δ)
    (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ∃ (c : ℝ) (F G : TestList), 0 < c ∧
      (∀ m : ℕ, 0 < m → (∀ i, IsCompactFamily ![F m i, G m i]) ∧
        c ≤ |(m : ℝ)⁻¹ * ∑ i, response μ Δ v (F m i) (G m i)|) ∧
      ∀ p : ℝ, 1 ≤ p →
        VanishesInLp μ.toMeasure (fieldAverage μ F G) atTop p ∧
        VanishesInLp ν.val.toMeasure (meshAverage ν z F G)
          (atTop.curry (𝓝[>] (0 : ℝ))) p := by
  obtain ⟨c, B, hc, hB, hf⟩ := exists_family h hv hn
  have hex (m : ℕ) : ∃ F G : Fin m → RealTest, 0 < m → GoodFamily μ Δ v c B F G := by
    by_cases hm : 0 < m
    · obtain ⟨F, G, hg⟩ := hf m hm
      exact ⟨F, G, fun _ => hg⟩
    exact ⟨0, 0, fun hm' => (hm hm').elim⟩
  choose F G hfg using hex
  refine ⟨c, F, G, hc, fun m hm => ⟨(hfg m hm).compact, (hfg m hm).lower⟩, ?_⟩
  intro p hp
  constructor
  · have hu : ∀ᶠ m : ℕ in atTop, Controlled μ.toMeasure
        (fun i => fieldRead (F m i)) (fun i => fieldRead (G m i)) B :=
      (eventually_gt_atTop 0).mono fun m hm => (hfg m hm).field_control h hB hm
    exact controlled_norm_zero (n := id) (X := fun m i => fieldRead (F m i))
      (Y := fun m i => fieldRead (G m i)) tendsto_id hB hu hp
  let l := (atTop : Filter ℕ).curry (𝓝[>] (0 : ℝ))
  have ht : Tendsto (fun r : ℕ × ℝ => r.1) l atTop := by
    refine tendsto_atTop.mpr fun n => eventually_curry_iff.mpr ?_
    exact (eventually_ge_atTop n).mono fun _ hm => Eventually.of_forall fun _ => hm
  have hu : ∀ᶠ r in l, Controlled ν.val.toMeasure
      (fun i => meshRead z r.2 (F r.1 i)) (fun i => meshRead z r.2 (G r.1 i)) (B + 1) := by
    apply eventually_curry_iff.mpr
    exact (eventually_gt_atTop 0).mono fun m hm => (hfg m hm).mesh_control h hB hm
  exact controlled_norm_zero (X := fun r i => meshRead z r.2 (F r.1 i))
    (Y := fun r i => meshRead z r.2 (G r.1 i)) ht (by positivity : 0 < B + 1) hu hp

end StressTensor.IsingIII.Score
end
