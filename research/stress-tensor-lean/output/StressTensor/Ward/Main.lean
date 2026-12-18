module

public import StressTensor.Ward.Cell
public import StressTensor.Ward.Criterion
public import StressTensor.Ward.Dilation
public import StressTensor.Ward.Response
public import StressTensor.Ward.TraceContact
public import StressTensor.Ward.Resolution

/-! The actual spin experiment gives the displacement estimate at all
magnetic orders. The two-scale route is in `Ward.displacement` and
`Ward.ward`. A direct one-scale criterion is also provided below. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {R : WightmanFamily 2} {ℓ : ℝ × ℝ} {Δ : ℝ} {T : StressInsertion}

/-- Finite reports on a common support exist at every positive mesh. -/
theorem exists_experiments (z : ℝ → NormalizationFactor) {m : ℕ}
    {f : Fin m → RealTest} (hf : IsCompactFamily f) :
    ∃ P : ℝ → Experiment, ∀ a, 0 < a → Valid (P a) z a f := by
  have hx (a : ℝ) : ∃ P, 0 < a → Valid P z a f := by
    by_cases h : 0 < a
    · obtain ⟨P, hP⟩ := exists_experiment z h hf
      exact ⟨P, fun _ => hP⟩
    obtain ⟨P, _⟩ := exists_experiment z zero_lt_one hf
    exact ⟨P, fun ha => False.elim (h ha)⟩
  exact Classical.axiomOfChoice hx

/-- Comparing just one adequate family of reports for each pair of tests
suffices. The lattice templates and the reports use the *same* field unit. -/
theorem ward_of_cell_comparison (h : IsMagneticCFTLimit ν z μ R Δ)
    (hT : HasSmearedLimit ν z ℓ T)
    (hc : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
      ∀ v : Fin 3 → RealTest, IsCompactFamily v →
      ∃ P : ℝ → Experiment, (∀ᶠ a in 𝓝[>] (0 : ℝ), Valid (P a) z a f) ∧
        Tendsto (fun a => smearedMoment ν z ℓ a (strain v) f -
          (P a).total ν (fun _ => deformation a Δ v)) (𝓝[>] 0) (𝓝 0)) :
    HasWardIdentity μ Δ T := by
  apply (ward_iff_balance h.1 hT).mpr
  intro m f hf v hv
  obtain ⟨P, hp, ht⟩ := hc m f hf v hv
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp] with a ha hh
  rw [(P a).displacement ν ha hh]

end StressTensor.Ward
end
