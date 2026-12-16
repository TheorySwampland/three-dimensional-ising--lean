module

public import UniqueCFT.Lattice.SignedPivot.Witness
public import UniqueCFT.Lattice.SignedPivot.Support

/-! The same product approximation works for predictions in either
direction. Inner products with the input reading give the coefficients.
The output readings are odd parts of the positive exponentials. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
open UniqueCFT.Transfer Report.Collar Entropy.Kosaki
open QFTModel.Ising3D (SpinConfiguration)

variable {S T : Finset Site} {F G : SpinConfiguration → ℝ}
    {m : ℕ} {j : ℕ} {w : Realization ν p a μ}
    {c : Fin m → ℝ} {x y : Fin m → Lp ℝ 2 (law μ)} {δ : ℝ}

variable {N : ℕ} {f : Fin m → RealTest} {K : ℝ}

theorem forward (hn : 0 < N) (hd : dist (exactVector w j S T) (basis c x y) ≤ δ)
    (hc : ∀ i, |c i| * ‖x i‖ ≤ K)
    (he : ∀ i, y i =ᵐ[law μ] fun ω => positiveReading ν p N (f i) (w.spin j ω))
    (hl : ∀ i, SpinLocal T (positiveReading ν p N (f i)))
    (lf : SpinLocal S F) (hf : ∀ σ, |F σ| ≤ 1) (ho : ∀ σ, F (fun i => !σ i) = -F σ) :
    ∃ d : Fin m → ℝ, (∀ i, |d i| ≤ K) ∧
      (∫ σ, |recordPrediction ν.val S T F σ - ∑ i, d i * sinhReading ν p N (f i) σ|
        ∂ν.val.toMeasure) ≤ δ := by
  let d := coefficient c x (reading w j S F)
  refine ⟨d, fun i => (coefficient_bound (reading_norm w j lf hf) i).trans (hc i), ?_⟩
  simp_rw [← positive_odd ν p hn]
  apply odd_prediction ν lf ho hl d
  intro H lh hh
  have hk (i : Fin m) : ⟪y i, reading w j T H⟫ =
      ∫ σ, positiveReading ν p N (f i) σ * H σ ∂ν.val.toMeasure :=
    inner_of_sample (w.measure j) (Reads.measurable (hl i)) (Reads.measurable lh)
      (he i) (reading_ae w j lh)
  simp only [d, coefficient, ← hk, mul_assoc]
  exact paired_error hd lf lh hf hh

theorem backward (hn : 0 < N) (hd : dist (exactVector w j S T) (basis c x y) ≤ δ)
    (hc : ∀ i, |c i| * ‖y i‖ ≤ K)
    (he : ∀ i, x i =ᵐ[law μ] fun ω => positiveReading ν p N (f i) (w.spin j ω))
    (hl : ∀ i, SpinLocal S (positiveReading ν p N (f i)))
    (lg : SpinLocal T G) (hg : ∀ σ, |G σ| ≤ 1) (ho : ∀ σ, G (fun i => !σ i) = -G σ) :
    ∃ d : Fin m → ℝ, (∀ i, |d i| ≤ K) ∧
      (∫ σ, |recordPrediction ν.val T S G σ - ∑ i, d i * sinhReading ν p N (f i) σ|
        ∂ν.val.toMeasure) ≤ δ := by
  let d := coefficient c y (reading w j T G)
  refine ⟨d, fun i => (coefficient_bound (reading_norm w j lg hg) i).trans (hc i), ?_⟩
  simp_rw [← positive_odd ν p hn]
  apply odd_prediction ν lg ho hl d
  intro H lh hh
  have hk (i : Fin m) : ⟪x i, reading w j S H⟫ =
      ∫ σ, positiveReading ν p N (f i) σ * H σ ∂ν.val.toMeasure :=
    inner_of_sample (w.measure j) (Reads.measurable (hl i)) (Reads.measurable lh)
      (he i) (reading_ae w j lh)
  simp only [d, coefficient, ← hk, mul_assoc, mul_comm (G _) (H _),
    mul_comm ⟪y _, reading w j T G⟫ ⟪x _, reading w j S H⟫]
  exact paired_error hd lh lg hh hg

end UniqueCFT.SignedPivot
end
