module

public import StressTensor.IsingIII.Covariance.Envelope
import StressTensor.Contact.Test
import Mathlib.Analysis.Normed.Group.Tannery

/-! Dominated convergence for the displacement series with two independent
test windows. The second point may depend on the displacement. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {H G : Point 2 → Tensor}
    {ι : Type*} {l : Filter ι} {u v : ι → Point 2} {p q : Point 2}

/-- A common summable majorant for arbitrary locations of both tests. -/
theorem test_envelope (ht : HasStressTwoPoint ν z ℓ C K)
    (hH : IsTensorTest H) (hG : IsTensorTest G) :
    ∃ b : Site → ℝ, Summable b ∧ ∀ p q : Point 2, ∀ d : Site,
      ‖latticeCovariance ν ℓ (H p) (G q) d‖ ≤ b d := by
  obtain ⟨_, L, hL⟩ := Contact.test_bound (f := (Fin.elim0 : Fin 0 → RealTest))
    hH (fun i => Fin.elim0 i)
  obtain ⟨_, M, hM⟩ := Contact.test_bound (f := (Fin.elim0 : Fin 0 → RealTest))
    hG (fun i => Fin.elim0 i)
  refine ⟨_, (envelope_summable ht).mul_left (max L M ^ 2), fun p q d => ?_⟩
  rw [Real.norm_eq_abs]
  exact covariance_le ν ℓ (fun i j => (hL.tensor p i j).trans (le_max_left _ _))
    (fun i j => (hM.tensor q i j).trans (le_max_right _ _)) d

/-- Convergence at a fixed lattice displacement follows entry by entry. -/
theorem tendsto_pair (ν : CriticalState) (ℓ : ℝ × ℝ)
    (hH : IsTensorTest H) (hG : IsTensorTest G)
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 q)) (d : Site) :
    Tendsto (fun i => latticeCovariance ν ℓ (H (u i)) (G (v i)) d) l
      (𝓝 (latticeCovariance ν ℓ (H p) (G q) d)) := by
  have expand (x y : Point 2) := covariance_entries ν ℓ (H x) (G y) d
  simp only [expand]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((((hH.2.2 i.1 i.2).continuous.tendsto p).comp hu).mul
    (((hG.2.2 j.1 j.2).continuous.tendsto q).comp hv)).mul_const _

/-- For each fixed displacement the second sample has a limit. Uniform
convergence of the sample positions over displacements is unnecessary. -/
theorem tendsto_series (ht : HasStressTwoPoint ν z ℓ C K)
    (hH : IsTensorTest H) (hG : IsTensorTest G) {w : ι → Site → Point 2}
    (hu : Tendsto u l (𝓝 p)) (hw : ∀ d, Tendsto (fun i => w i d) l (𝓝 q)) :
    Tendsto (fun i => ∑' d, latticeCovariance ν ℓ (H (u i)) (G (w i d)) d) l
      (𝓝 (∑' d, latticeCovariance ν ℓ (H p) (G q) d)) := by
  obtain ⟨_, hb, h⟩ := test_envelope ht hH hG
  exact tendsto_tsum_of_dominated_convergence hb
    (fun d => tendsto_pair ν ℓ hH hG hu (hw d) d)
    (.of_forall fun i d => h (u i) (w i d) d)

theorem continuous_density (ht : HasStressTwoPoint ν z ℓ C K)
    (hH : IsTensorTest H) (hG : IsTensorTest G) :
    Continuous (fun x => ∑' d, latticeCovariance ν ℓ (H x) (G x) d) :=
  continuous_iff_continuousAt.mpr fun x =>
    tendsto_series ht hH hG (w := fun y _ => y) (p := x) (q := x)
      tendsto_id (fun _ => tendsto_id)

/-- The local covariance density is supported inside the first window,
even when the two tests have different supports. -/
theorem integrable_density (ht : HasStressTwoPoint ν z ℓ C K)
    (hH : IsTensorTest H) (hG : IsTensorTest G) :
    Integrable (fun x => ∑' d, latticeCovariance ν ℓ (H x) (G x) d) volume := by
  apply (continuous_density ht hH hG).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hH.1
  intro x hx
  by_contra h
  exact hx (by simp [image_eq_zero_of_notMem_tsupport h, latticeCovariance, contract])

end StressTensor.IsingIII.Covariance
