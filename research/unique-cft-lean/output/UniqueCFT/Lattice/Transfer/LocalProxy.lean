module

public import UniqueCFT.Lattice.Transfer.SensorAnnulus
public import UniqueCFT.Lattice.Transfer.SensorProxy
public import UniqueCFT.Lattice.Transfer.Bounded
public import UniqueCFT.Lattice.Transfer.ProxyLimit
public import UniqueCFT.Entropy.Transfer.Representation
public import UniqueCFT.Entropy.Kosaki.GermWitness
import IsingI.Auxiliary
import Mathlib.Tactic.Linarith

/-!
# A witness in the local bulk field for each distant matrix element
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Kosaki Mixing
open Coupling (localField localField_le law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A H : ℕ → Finset Site} {o : ℕ → Site} {r R : ℕ → ℕ}
    {z : Sharp.Position} {V : Set Sharp.Position} {x y ε : ℝ}

theorem Realization.local_proxy (Z : Realization ν p a μ)
    (hv : ∀ w, x < dist w z → dist w z < y → w ∈ V)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hx : 0 ≤ x) (hy : x < y)
    (hr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 x))
    (hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y))
    (hi : ∀ᶠ n in atTop, ∀ i ∈ A n, latticeRadius (i - o n) ≤ r n)
    (he : ∀ᶠ n in atTop, ∀ j ∈ H n, R n ≤ latticeRadius (j - o n))
    {F G : ℕ → SpinConfiguration → ℝ}
    (lf : ∀ n, SpinLocal (A n) (F n)) (lg : ∀ n, SpinLocal (H n) (G n))
    (hf : ∀ n τ, |F n τ| ≤ 1) (hg : ∀ n τ, |G n τ| ≤ 1)
    {u : ℕ → Lp ℝ 2 (law μ)}
    (hu : ∀ n, u n =ᵐ[law μ] fun ω => G n (Z.spin n ω)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ b ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure, ‖b‖ ≤ 1 ∧
      |(∫ τ, F n τ * G n τ ∂ν.val.toMeasure) - ⟪bulkMap μ b, u n⟫| ≤ ε := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ Z.limit
  obtain ⟨L⟩ := exists_local_sensor (mΞ := localField V) (Z := Prod.fst)
    hv Z.limit hK (Z.windows V) ho hx hy hr hR hi he (half_pos hε)
  have hm := (limit_law μ).measurable.mono le_rfl (localField_le V)
  filter_upwards [Sensor.single (mΞ := localField V) L hm Z.measure lf lg hf hg (half_pos hε)]
    with n hn
  obtain ⟨W, hW, hb, ht⟩ := hn
  obtain ⟨b, hl, hb', hw⟩ := bounded_lpMeas_pullback (limit_law μ) (localField_le V)
    zero_le_one hW hb
  have hp : ⟪bulkMap μ b, u n⟫ = ∫ ω, G n (Z.spin n ω) * W ω ∂law μ := by
    rw [real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu n, hw] with ω h₁ h₂
    rw [h₁, h₂, Real.inner_apply]
  rw [add_halves] at ht
  exact ⟨b, hl, hb', by rw [hp]; exact ht⟩

end UniqueCFT.Transfer
end
