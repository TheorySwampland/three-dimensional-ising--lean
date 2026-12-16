module

public import UniqueCFT.Lattice.Transfer.UnitProxy
public import UniqueCFT.Lattice.Transfer.DiskPrediction
public import UniqueCFT.Entropy.Transfer.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local field representatives of convergent lattice actions

The remote test is fixed before choosing the precision of the magnetic
sensor. The final representative is common to all remote tests.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Mixing
open Coupling (localField localField_le law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Z : Realization ν p a μ} {A H : ℕ → Finset Site} {o : ℕ → Site} {r R : ℕ → ℕ}
    {z : Sharp.Position} {V U : Set Sharp.Position} {x y K L : ℝ}
    {D : ℕ → Site → Prop}
    {F G : ℕ → SpinConfiguration → ℝ} {v u : Lp ℝ 2 μ.toMeasure}

structure LocalZone (a : ℕ → ℝ) (A : ℕ → Finset Site) (D : ℕ → Site → Prop)
    (V U : Set Sharp.Position) where
  center : Sharp.Position
  o : ℕ → Site
  r : ℕ → ℕ
  R : ℕ → ℕ
  x : ℝ
  y : ℝ
  inside : ∀ w, x < dist w center → dist w center < y → w ∈ V
  ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 center)
  hx : 0 ≤ x
  hy : x < y
  hr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 x)
  hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y)
  hi : ∀ᶠ n in atTop, ∀ i ∈ A n, latticeRadius (i - o n) ≤ r n
  he : ∀ᶠ n in atTop, ∀ j : Site, latticePoint (a n) j ∈ U →
    D n j ∧ R n ≤ latticeRadius (j - o n)

theorem ApproxProxy.unit_direction (h : ApproxProxy ν A D F 1)
    (g : LocalZone a A D V U) (hf : Samples Z F v) (hg : Samples Z G u)
    (hs : ∀ n, ∀ i ∈ H n, latticePoint (a n) i ∈ U)
    (lg : ∀ n, SpinLocal (H n) (G n)) (bg : ∀ n τ, |G n τ| ≤ 1) :
    Direction (lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) 1 v u := by
  have ht := hf.pairing hg
  obtain ⟨_, w, hw, he⟩ := hg
  apply Direction.moving_unit hw
  intro δ hδ
  have he' : 0 < δ / 3 := by positivity
  have h₁ : ∀ᶠ n in atTop, ∀ j ∈ H n, D n j :=
    g.he.mono fun n hn j hj => (hn j (hs n j hj)).1
  have h₂ : ∀ᶠ n in atTop, ∀ j ∈ H n, g.R n ≤ latticeRadius (j - g.o n) :=
    g.he.mono fun n hn j hj => (hn j (hs n j hj)).2
  obtain ⟨W, lw, bw, hp⟩ := h.unit_tests he' h₁ lg bg
  have hb := Z.local_proxy g.inside g.ho g.hx g.hy g.hr g.hR g.hi h₂ lw lg bw bg he he'
  filter_upwards [Metric.tendsto_nhds.mp ht _ he', hp, hb] with n hn h₁ h₂
  obtain ⟨b, hN, bn, bt⟩ := h₂
  refine ⟨b, hN, bn, ?_⟩
  rw [Real.dist_eq] at hn
  rw [abs_le] at h₁ bt ⊢
  rw [abs_lt] at hn
  constructor <;> linarith only [h₁, bt, hn]

theorem ApproxProxy.direction (h : ApproxProxy ν A D F K)
    (g : LocalZone a A D V U) (hf : Samples Z F v) (hg : Samples Z G u)
    (hs : ∀ n, ∀ i ∈ H n, latticePoint (a n) i ∈ U)
    (lg : ∀ n, SpinLocal (H n) (G n)) (bg : ∀ n τ, |G n τ| ≤ L) (hk : 0 < K) :
    Direction (lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) K v u := by
  have hl : 0 < |L| + 1 := by positivity
  apply Direction.of_normalized hk hl
  exact (h.normalize hk).unit_direction g (hf.normalize _) (hg.normalize _) hs
    (fun n σ τ he => congrArg ((|L| + 1)⁻¹ * ·) (lg n σ τ he))
    (fun n τ => normalize_le hl ((bg n τ).trans
      ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))))

theorem ApproxProxy.representative (h : ApproxProxy ν A D F K)
    (g : LocalZone a A D V U) (hf : Samples Z F v) (hk : 0 < K) :
    ∃ w ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure, ‖w‖ ≤ K ∧
      ∀ x ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure, ⟪w,x⟫ = ⟪v,x⟫ := by
  have : Fact (localField V ≤ (inferInstance : MeasurableSpace TemperedField)) :=
    ⟨localField_le _⟩
  refine directional_representative hk.le (local_cylinder_dense μ U) ?_
  rintro x ⟨k, f, B, C, h₁, h₂, h₃, h₄⟩
  obtain ⟨T, G, u, hs, lg, bg, hu, he⟩ := Z.cylinder f h₁ h₂ h₃ h₄
  exact h.direction g hf (G := G) ⟨fun n => Reads.measurable (lg n), u, hu, he⟩ hs lg bg hk

end UniqueCFT.Transfer
end
