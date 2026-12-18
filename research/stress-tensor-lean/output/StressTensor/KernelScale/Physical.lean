module

public import StressTensor.KernelScale.Unit
public import StressTensor.KernelScale.Center
public import StressTensor.KernelScale.Removal

/-! The physical-unit version of the moving cube and erasure lemmas.
Choose a variance probe only inside the proof. The conclusions refer to
the prescribed law of the magnetic witness. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (Ambient)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    {ι : Type*} {l : Filter ι} {c : Point 2} {m : ℝ}
    {u : ι → Point 2} {r : ι → ℝ} {b : ι → Ambient μ} {x : Ambient μ}

include h

private theorem variance_witness :
    ∃ (p : NormalizationTest) (a : ℕ → ℝ) (d : ℝ) (η : FieldLaw),
      0 < d ∧ η = μ.map (fun ω => d • ω) ∧
      IsSubsequentialScalingLimit ν p a η ∧ IsScaleCovariant η Δ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨d, hd, _, hs, hl, _⟩ := realization_in_probe h p
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact ⟨p, a, d, _, hd, rfl, hl.isSubsequentialScalingLimit ⟨ha, ht⟩, hs⟩

theorem physical_erase (U : Set (Point 2)) (c : Point 2) (hm : 0 < m) :
    space μ (U ∩ (Metric.ball c m ∪ {x | m < ‖x - c‖})) = space μ U := by
  obtain ⟨p, a, d, η, hd, he, hη, _⟩ := variance_witness h
  refine le_antisymm (UniqueCFT.Radial.localSpace_mono μ Set.inter_subset_left) ?_
  intro v hv
  have hv' : change hd he v ∈ space η (U ∩ (Metric.ball c m ∪ {x | m < ‖x - c‖})) := by
    rw [erase_boundary hη U c hm]
    exact change_mem hd he hv
  simpa using change_symm_mem hd he hv'

theorem physical_dense_off_boundary (c : Point 2) (hm : 0 < m) :
    space μ (Metric.ball c m ∪ {x | m < dist x c}) = ⊤ := by
  obtain ⟨p, a, d, η, hd, he, hη, _⟩ := variance_witness h
  apply top_unique
  intro v _
  have hv : change hd he v ∈ space η (Metric.ball c m ∪ {x | m < dist x c}) := by
    rw [dense_off_boundary_center hη c hm]
    exact Submodule.mem_top
  simpa using change_symm_mem hd he hv

theorem physical_ball (hm : 0 < m) (hu : Tendsto u l (𝓝 c))
    (hr : Tendsto r l (𝓝 m)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => (space μ (Metric.ball (u i) (r i))).starProjection (b i)) l
      (𝓝 ((space μ (Metric.ball c m)).starProjection x)) := by
  obtain ⟨p, a, d, η, hd, he, hη, hs⟩ := variance_witness h
  have ht := tendsto_ball_center hη hs hm hu hr ((change hd he).continuous.tendsto x |>.comp hb)
  have hl := (change hd he).symm.continuous.tendsto _ |>.comp ht
  simpa only [Function.comp_def, ← change_projection hd he,
    LinearIsometryEquiv.symm_apply_apply] using hl

theorem physical_exterior (hm : 0 < m) (hu : Tendsto u l (𝓝 c))
    (hr : Tendsto r l (𝓝 m)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => (space μ {y | r i < dist y (u i)}).starProjection (b i)) l
      (𝓝 ((space μ {y | m < dist y c}).starProjection x)) := by
  obtain ⟨p, a, d, η, hd, he, hη, hs⟩ := variance_witness h
  have ht := tendsto_exterior_center hη hs hm hu hr ((change hd he).continuous.tendsto x |>.comp hb)
  have hl := (change hd he).symm.continuous.tendsto _ |>.comp ht
  simpa only [Function.comp_def, ← change_projection hd he,
    LinearIsometryEquiv.symm_apply_apply] using hl

end StressTensor.KernelScale
end
