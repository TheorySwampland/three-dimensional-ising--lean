module

public import StressTensor.Kernel.Density
public import StressTensor.Kernel.Geometry
public import StressTensor.Mirror.Shell

/-! A full exterior record, truncated at any distance beyond the first
complete shell, gives exactly the same prediction as that shell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Mixing
open UniqueCFT.Transfer UniqueCFT.Coupling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {S T W : Finset Site} {F : SpinConfiguration → ℝ}
    {o : ℕ → Site} {m t : ℝ} {j : ℕ}

abbrev lift (r : Realization ν p a μ) (j : ℕ) :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (r.spin j) (r.measure j)

theorem lift_ae (r : Realization ν p a μ) (j : ℕ) {u : Mirror.Ambient ν}
    (h : u =ᵐ[ν.val.toMeasure] F) :
    lift r j u =ᵐ[law μ] fun ω => F (r.spin j ω) :=
  (Lp.coeFn_compMeasurePreserving u (r.measure j)).trans
    ((r.measure j).quasiMeasurePreserving.ae h)

theorem mem_spin (r : Realization ν p a μ) {u : Lp ℝ 2 (law μ)}
    (hf : SpinLocal S F) (h : u =ᵐ[law μ] fun ω => F (r.spin j ω)) :
    u ∈ spinSpace (r.measure j) S := by
  obtain ⟨g, rfl⟩ := hf.exists_test
  exact ⟨g, Lp.ext ((recordMap_ae _ _ _).trans h.symm)⟩

theorem lift_mem (r : Realization ν p a μ) (j : ℕ) {u : Mirror.Ambient ν}
    (hf : SpinLocal S F) (h : u =ᵐ[ν.val.toMeasure] F) :
    lift r j u ∈ spinSpace (r.measure j) S :=
  mem_spin r hf (lift_ae r j h)

/-- The finite Markov identity applied to the ambient coupling. -/
theorem projection_eq (r : Realization ν p a μ) {u : Lp ℝ 2 (law μ)}
    (hf : SpinLocal S F) (h : u =ᵐ[law μ] fun ω => F (r.spin j ω))
    (hw : W ⊆ T) (hsep : UniqueCFT.Entropy.Transfer.Separates ν.val S W T) :
    (spinSpace (r.measure j) T).starProjection u =
      (spinSpace (r.measure j) W).starProjection u := by
  have he := spin_projection_predicts (r.measure j) W hf h
  have hp := (recordPrediction_local ν.val S W F).mono hw
  refine eq_starProjection_of_mem_of_inner_eq_zero (mem_spin r hp he) ?_
  intro v hv
  obtain ⟨g, hg⟩ := recordSpace_read (measurable_record (r.measure j) T) v hv
  have hl : SpinLocal T (g ∘ readPattern T) :=
    fun σ τ ht => congrArg g (reads_pattern T σ τ ht)
  rw [inner_sub_left, sub_eq_zero,
    inner_of_sample (r.measure j) (Reads.measurable hf) (Reads.measurable hl) h hg,
    inner_of_sample (r.measure j) (Reads.measurable hp) (Reads.measurable hl) he hg]
  exact (recordPrediction_separated ν hsep hf hl).symm

theorem projection_shell (r : Realization ν p a μ) {u : Lp ℝ 2 (law μ)}
    (hf : SpinLocal S F) (h : u =ᵐ[law μ] fun ω => F (r.spin j ω))
    (hS : S ⊆ inner a o m j) (ht : m ≤ t) :
    (spinSpace (r.measure j) (outer a o t j)).starProjection u =
      (spinSpace (r.measure j) (shell (o j) (⌊t / a j⌋₊ + 1))).starProjection u := by
  refine projection_eq r hf h (layer_subset a o t j) (separates_shell ν ?_ ?_)
  · intro i hi
    exact Nat.lt_succ_of_le ((mem_inner.mp (hS hi)).trans
      (Nat.floor_mono (div_le_div_of_nonneg_right ht (r.limit.1.1 j).le)))
  · intro i hi
    exact (mem_outer.mp hi).2

theorem lift_Q (r : Realization ν p a μ) (j : ℕ) (t : ℝ)
    {u : Mirror.Ambient ν} (hf : SpinLocal S F) (h : u =ᵐ[ν.val.toMeasure] F) :
    (spinSpace (r.measure j) (Mirror.rim t)).starProjection (lift r j u) =
      lift r j (Mirror.Q ν t u) := by
  have hu : u = Mirror.reading ν hf := Lp.ext (h.trans (Mirror.reading_ae ν hf).symm)
  apply Lp.ext
  refine (spin_projection_predicts (r.measure j) (Mirror.rim t) hf (lift_ae r j h)).trans ?_
  rw [hu]
  exact (lift_ae r j (Mirror.Q_ae ν t hf)).symm

end StressTensor.Kernel
end
