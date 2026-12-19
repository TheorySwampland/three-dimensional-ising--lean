module

public import StressTensor.IsingIII.Score.Sparse.Polynomial
public import StressTensor.IsingIII.Score.Sparse.LayoutEquiv
import Mathlib.Tactic.Positivity

/-! A common weight and radius for every calibration. Each additional
group gives another opportunity for the weight to vanish. The number
of spins in a single group controls the magnetic degree that is preserved. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open UniqueCFT.Report.Spatial (Cube)

def rangeOf (k n : ℝ → ℕ) (a : ℝ) := 4 * (k a * n a + 1)

def sparseWeight (k n : ℝ → ℕ) : Weight :=
  fun a σ p => weightOf (fun j => groupSites (k a) j p) (n a) σ

variable {k n : ℝ → ℕ}

/-- The six signed axes occur together at every radius. No spatial
averaging or auxiliary randomness is used to obtain cubic symmetry. -/
theorem local_weight
    (hr : Tendsto (fun a => a * (rangeOf k n a : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsLocalWeight (rangeOf k n) (sparseWeight k n) := by
  refine ⟨hr, ?_, fun a σ p => weightOf_nonneg _ _ σ,
    fun a p => continuous_weightOf _ _, ?_, ?_, ?_, ?_⟩
  · intro a _
    unfold rangeOf
    omega
  · intro a p σ τ he
    apply (groupSites_layout (k a) p).locality
    intro y hy
    simpa only [sub_add_cancel] using he (y - p) hy
  · intro a σ x y
    exact weightOf_add (k a) (n a) x y σ
  · intro a σ x
    exact (groupSites_layout (k a) x).flip (n a) σ
  · intro a π ε σ x
    exact weightOf_cube (k a) (n a) x (⟨π, ε⟩ : Cube) σ

theorem weight_mean (ν : CriticalState) (hk : ∀ a, 0 < k a) (n : ℝ → ℕ)
    (a : ℝ) (x : Site) :
    (∫ σ, sparseWeight k n a σ x ∂ν.val.toMeasure) = 1 :=
  (groupSites_layout (k a) x).mean ν (hk a) (n a)

private theorem contract_weight (A B : Tensor) (w : ℝ) :
    contract A (w • B) = w * contract A B := by
  rw [contract_comm, contract_smul_left, contract_comm B]

/-- At any mesh, every magnetic degree smaller than the group size
is preserved simultaneously for all choices of admissible stress sites. -/
theorem exact_degree (ν : CriticalState) (ℓ : ℝ × ℝ) (k n : ℝ → ℕ) {a : ℝ}
    {m t : ℕ} (hm : m < 6 * k a) {p : Fin t → Site} (hs : Apart (rangeOf k n a) p)
    (A : Fin t → Tensor) {P : SpinConfiguration → ℝ} (hP : P ∈ spinPolynomials m) :
    (∫ σ, (∏ i, contract (A i) (template ℓ (sparseWeight k n) a σ (p i))) *
      P σ ∂ν.val.toMeasure) =
    ∫ σ, (∏ i, contract (A i) (latticeTensor ℓ σ (p i))) * P σ ∂ν.val.toMeasure := by
  simp only [template, contract_weight]
  exact erase_polynomial ν ℓ (fun i => groupSites_layout (k a) (p i)) hs hm A hP

theorem weight_matches (ν : CriticalState) (ℓ : ℝ × ℝ) (n : ℝ → ℕ)
    (hk : Tendsto k (𝓝[>] (0 : ℝ)) atTop) :
    Matches ν ℓ (rangeOf k n) (sparseWeight k n) := by
  intro m
  filter_upwards [hk.eventually (eventually_gt_atTop m)] with a ha t p hs A P hP
  exact exact_degree ν ℓ k n (m := m) (a := a) (by omega) hs A hP

end StressTensor.IsingIII.Score.Sparse
end
