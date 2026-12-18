module

public import StressTensor.Joint.Fusion.Bound
public import StressTensor.Kernel.Transfer
public import UniqueCFT.Conformal.Radial.Strong

/-! Locality and the tower identity for individual continuum shells,
both inherited from the same moving microscopic observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory Metric QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ} {D : ShellData μ}
    {a : ℕ → ℝ} {x : Point 2} {o : ℕ → Site} {ρ r : ℝ}

/-- Each slot is local inside every slightly larger cube, has bounded
representatives and projects to the reading on a larger cube. -/
structure ShellLaw (x : Point 2) (f : ℝ → Ambient μ) : Prop where
  bound : ∀ r, 0 < r → Capped (μ := μ) (f r)
  inside : ∀ r R, 0 < r → r < R → f r ∈ localSpace μ (ball x R)
  project : ∀ r R, 0 < r → r < R →
    (space μ (exterior x R)).starProjection (f r) = f R

theorem ShellLaw.far {f : ℝ → Ambient μ} (h : ShellLaw x f) {y : Point 2}
    (hr : 0 < r) (hg : ρ + r < dist y x) : f r ∈ localSpace μ (exterior y ρ) := by
  apply localSpace_mono μ _ (h.inside r (dist y x - ρ) hr (by linarith))
  intro q hq
  have hc := mem_ball.mp hq
  change ρ < dist q y
  rw [dist_comm]
  linarith only [hc, dist_triangle y q x]

theorem ShellLaw.pair {f : ℝ → Ambient μ} (h : ShellLaw x f)
    (hr : 0 < r) (hρ : r < ρ) {u : Ambient μ} (hu : u ∈ localSpace μ (exterior x ρ)) :
    ⟪f r, u⟫ = ⟪f ρ, u⟫ := by
  rw [← h.project r ρ hr hρ, inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (show u ∈ space μ (exterior x ρ) from hu)]

theorem shell_law (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    {F : ℕ → SpinConfiguration → ℝ} (hf : ∀ j, SpinLocal (stencil (o j)) (F j))
    {v : ℝ → Ambient μ}
    (ht : ∀ s : ℝ, 0 < s →
      Tendsto (fun j => pull w j s (hf j)) atTop (𝓝 (bulkMap μ (v s)))) :
    ShellLaw x v := by
  let u j := Kernel.lift w j (Mirror.reading ν (hf j))
  have hw (s : ℝ) (hs : 0 < s) :
      Kernel.Weak (bulkMap μ) (fun j => Kernel.forecast w o s j (u j)) (v s) := by
    intro y
    have h := (tendsto_const_nhds (x := bulkMap μ y)).inner (𝕜 := ℝ) (ht s hs)
    rw [LinearIsometry.inner_map_map] at h
    exact h
  have hb (s : ℝ) (hs : 0 < s) : ∀ᶠ j in atTop,
      ‖Kernel.forecast w o s j (u j)‖ ≤ ‖bulkMap μ (v s)‖ + 1 :=
    (ht s hs).norm.eventually_le_const (lt_add_one _)
  refine ⟨fun _ hs => limit_capped w hf ht hs, ?_, ?_⟩
  · intro s R hs hR
    exact Kernel.localization w (hc.inside ho (hs.trans hR)) (hw s hs) (hb s hs)
      (Kernel.forecast_mem w o hs hR u)
  intro s R hs hR
  have hu : ∀ᶠ j in atTop, u j ∈ spinSpace (w.measure j) (Kernel.inner a o s j) := by
    filter_upwards [layer_large w.limit.1 hs] with j hj
    refine Kernel.lift_mem w j ((hf j).mono ?_) (Mirror.reading_ae ν (hf j))
    intro i hi
    rw [Kernel.mem_inner]
    exact (mem_stencil.mp hi).trans (Nat.le_of_lt_succ hj)
  exact (bulkMap μ).injective
    (tendsto_nhds_unique (hc.layers ho hs hR (hw s hs) (hb s hs) hu) (ht R (hs.trans hR)))

theorem Strong.laws (h : Strong ν p μ z L D) (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (x : Point 2) :
    (∀ A, ShellLaw x (fun s => D.stress x s A)) ∧ ShellLaw x (D.magnetic x) := by
  let o (j : ℕ) := roundSite (a j) x
  have ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) := round_tendsto w x
  exact ⟨fun A => shell_law w hc ho (fun j => stress_local (L (a j)⁻¹) (a j) (o j) A)
      (fun s hs => (h w x o ho s hs).1 A),
    shell_law w hc ho (fun j => magnetic_local z (a j) (o j))
      (fun s hs => (h w x o ho s hs).2)⟩

end StressTensor.Joint
end
