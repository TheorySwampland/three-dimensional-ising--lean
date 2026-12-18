module

public import StressTensor.Joint.Realization
import UniqueCFT.Limit.Unit

/-! Identification at every separated configuration. The small shell
radius may be chosen after the configuration is fixed. The resulting
moment is independent of the choice and of all microscopic site paths. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {ρ : ℝ} {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ}
    {D : ShellData μ} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}

/-- No common rate, norm bound for a product, or regularity in the center
is needed. The two species of sites may move independently. -/
theorem Strong.realized (h : Strong ν p μ z L D) (w : Realization ν p a μ)
    (hρ : 0 < ρ) (hxy : Apart (Sum.elim x y) ρ) (A : Fin k → Tensor)
    {u : ℕ → Fin k → Site} {v : ℕ → Fin m → Site}
    (hu : ∀ i, Tendsto (fun j => latticePoint (a j) (u j i)) atTop (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun j => latticePoint (a j) (v j i)) atTop (𝓝 (y i))) :
    Tendsto (fun j => latticeMoment ν z (L (a j)⁻¹) (a j) (u j) (v j) A)
      atTop (𝓝 (D.moment x y A ρ)) := by
  let center (i : Fin k ⊕ Fin m) (j : ℕ) := Sum.elim (u j) (v j) i
  let F (i : Fin k ⊕ Fin m) (j : ℕ) := raw z (L (a j)⁻¹) (a j) (u j) (v j) A i
  have hf (i j) : UniqueCFT.Mixing.SpinLocal (stencil (center i j)) (F i j) :=
    raw_local z _ _ _ _ _ _
  have ho (i : Fin k ⊕ Fin m) :
      Tendsto (fun j => latticePoint (a j) (center i j)) atTop (𝓝 (Sum.elim x y i)) := by
    cases i with
    | inl i => exact hu i
    | inr i => exact hv i
  simp only [lattice_eq, ShellData.moment_eq]
  refine joint_limit w hf (v := fun i s => D.slot x y A s i) ?_ ho hρ hxy
  intro i s hs
  cases i with
  | inl i => exact (h w (x i) (fun j => u j i) (hu i) s hs).1 (A i)
  | inr i => exact (h w (y i) (fun j => v j i) (hv i) s hs).2

theorem Strong.along (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (ha : IsVanishingMesh a) (hρ : 0 < ρ) (hxy : Apart (Sum.elim x y) ρ)
    (A : Fin k → Tensor) {u : ℕ → Fin k → Site} {v : ℕ → Fin m → Site}
    (hu : ∀ i, Tendsto (fun j => latticePoint (a j) (u j i)) atTop (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun j => latticePoint (a j) (v j i)) atTop (𝓝 (y i))) :
    Tendsto (fun j => latticeMoment ν z (L (a j)⁻¹) (a j) (u j) (v j) A)
      atTop (𝓝 (D.moment x y A ρ)) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  have hmesh : IsVanishingMesh (a ∘ s) := ⟨fun _ => ha.1 _, ha.2.comp hs⟩
  obtain ⟨t,ht,⟨w⟩⟩ := exists_realization (ν := ν) (hl.isSubsequentialScalingLimit hmesh)
  refine ⟨t, h.realized w hρ hxy A (u := u ∘ s ∘ t) (v := v ∘ s ∘ t) ?_ ?_⟩
  · exact fun i => ((hu i).comp hs).comp ht.tendsto_atTop
  · exact fun i => ((hv i).comp hs).comp ht.tendsto_atTop

theorem Strong.moving (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hρ : 0 < ρ) (hxy : Apart (Sum.elim x y) ρ)
    (A : Fin k → Tensor) {u : ℝ → Fin k → Site} {v : ℝ → Fin m → Site}
    (hu : ∀ i, Tendsto (fun b => latticePoint b (u b i)) (𝓝[>] 0) (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun b => latticePoint b (v b i)) (𝓝[>] 0) (𝓝 (y i))) :
    Tendsto (fun b => latticeMoment ν z (L b⁻¹) b (u b) (v b) A)
      (𝓝[>] 0) (𝓝 (D.moment x y A ρ)) := by
  apply UniqueCFT.tendsto_of_vanishing_mesh
  intro a ha
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  exact h.along hl ha hρ hxy A (u := u ∘ a) (v := v ∘ a)
    (fun i => (hu i).comp ht) (fun i => (hv i).comp ht)

theorem Strong.sample (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hρ : 0 < ρ) (hxy : Apart (Sum.elim x y) ρ) (A : Fin k → Tensor) :
    Tendsto (fun b => latticeMoment ν z (L b⁻¹) b (sample x b) (sample y b) A)
      (𝓝[>] 0) (𝓝 (D.moment x y A ρ)) :=
  h.moving hl hρ hxy A (sample_tendsto fun _ hb => nearest x hb)
    (sample_tendsto fun _ hb => nearest y hb)

theorem Strong.radius_independent (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hρ : 0 < ρ) (hxy : Apart (Sum.elim x y) ρ) {r : ℝ}
    (hr : 0 < r) (hxy' : Apart (Sum.elim x y) r) (A : Fin k → Tensor) :
    D.moment x y A ρ = D.moment x y A r :=
  tendsto_nhds_unique (h.sample hl hρ hxy A) (h.sample hl hr hxy' A)

end StressTensor.Joint
end
