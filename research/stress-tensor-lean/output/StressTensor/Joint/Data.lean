module

public import StressTensor.Joint.Replace
public import StressTensor.Mirror.Shell
public import UniqueCFT.Lattice.Transfer.Realization
public import UniqueCFT.Lattice.Transfer.RecordSpace

/-! One-slot shell data on a common field coupling. No joint moments,
supremum bounds or multilinearity are required in these hypotheses. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open scoped Topology

/-- Integer radius of the first layer outside the closed cube. -/
def layer (ρ a : ℝ) : ℕ := ⌊ρ / a⌋₊ + 1

/-- The two families of limiting point representatives seen on a shell.
Their radius is expressed in physical units. -/
structure ShellData (μ : FieldLaw) where
  stress : Point 2 → ℝ → Tensor → Lp ℝ 2 μ.toMeasure
  magnetic : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {k m : ℕ}

def pull (r : Realization ν p a μ) (j : ℕ) (ρ : ℝ) {o : Site}
    {F : SpinConfiguration → ℝ} (hF : SpinLocal (stencil o) F) : Lp ℝ 2 (law μ) :=
  (spinSpace (r.measure j) (shell o (layer ρ (a j)))).starProjection
    (Lp.compMeasurePreservingₗᵢ ℝ (r.spin j) (r.measure j) (Mirror.reading ν hF))

theorem pull_ae (r : Realization ν p a μ) (j : ℕ) (ρ : ℝ) {o : Site}
    {F : SpinConfiguration → ℝ} (hF : SpinLocal (stencil o) F) :
    pull r j ρ hF =ᵐ[law μ] fun ω => forecast ν (layer ρ (a j)) o F (r.spin j ω) := by
  apply spin_projection_predicts (r.measure j) _ hF
  exact (Lp.coeFn_compMeasurePreserving _ (r.measure j)).trans
    ((r.measure j).quasiMeasurePreserving.ae (Mirror.reading_ae ν hF))

/-- Strong prediction in a single slot on an arbitrary moving center
sequence. All comparisons use the same coupling chosen from the field law. -/
def Strong (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ) (D : ShellData μ) : Prop :=
  ∀ {a : ℕ → ℝ} (r : Realization ν p a μ) (x : Point 2) (o : ℕ → Site),
    Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) →
    ∀ ρ : ℝ, 0 < ρ →
    (∀ A : Tensor, Tendsto
      (fun j => pull r j ρ (stress_local (L (a j)⁻¹) (a j) (o j) A))
      atTop (𝓝 (bulkMap μ (D.stress x ρ A)))) ∧
    Tendsto (fun j => pull r j ρ (magnetic_local z (a j) (o j)))
      atTop (𝓝 (bulkMap μ (D.magnetic x ρ)))

/-- The corresponding mixed product is defined without fixing any
off-diagonal kernel in advance. -/
def ShellData.slot (D : ShellData μ) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (ρ : ℝ) : Fin k ⊕ Fin m → Lp ℝ 2 μ.toMeasure :=
  Sum.elim (fun i => D.stress (x i) ρ (A i)) (fun j => D.magnetic (y j) ρ)

def ShellData.moment (D : ShellData μ) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (ρ : ℝ) : ℝ :=
  ∫ φ, (∏ i, D.stress (x i) ρ (A i) φ) * (∏ j, D.magnetic (y j) ρ φ) ∂μ.toMeasure

theorem ShellData.moment_eq (D : ShellData μ) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (ρ : ℝ) :
    D.moment x y A ρ = ∫ φ, ∏ i, D.slot x y A ρ i φ ∂μ.toMeasure := by
  simp only [moment, Fintype.prod_sum_type, slot, Sum.elim_inl, Sum.elim_inr]

end StressTensor.Joint
end
