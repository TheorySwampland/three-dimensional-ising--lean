module

public import StressTensor.Kernel.Transfer
public import StressTensor.Kernel.Sensor
public import StressTensor.KernelGerm.Main
public import StressTensor.KernelScale.Removal

/-! Strong prediction from the actual critical spin lattice at every
fixed pair of positive radii. No spectral estimate, kernel convergence,
or conditional independence of the continuum field is an input. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {b m t M Δ : ℝ}
    {u : ℕ → Lp ℝ 2 (law μ)} {x : Lp ℝ 2 μ.toMeasure}

private theorem open_out (z : Point 2) (t : ℝ) : IsOpen {w | t < dist w z} :=
  isOpen_lt continuous_const (continuous_id.dist continuous_const)

private theorem disjoint_out (z : Point 2) (t : ℝ) :
    Disjoint (ball z t) {w | t < dist w z} :=
  Set.disjoint_left.mpr fun _ hi he => (mem_ball.mp hi).not_ge (le_of_lt he)

/-- All centers and all positive radii work on one coupling. -/
theorem cubic (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ) : Cubic r where
  inside := by
    intro o z ho m hm
    exact KernelGerm.limit r isOpen_ball (open_out z m) (disjoint_out z m)
      (KernelScale.dense_off_boundary_center r.limit z hm)
      (covers_inner r.limit.1 ho hm) (localizes_inner r hs ho hm)
  outside := by
    intro o z ho t ht
    exact KernelGerm.limit r (open_out z t) isOpen_ball (disjoint_out z t).symm
      (by rw [Set.union_comm]; exact KernelScale.dense_off_boundary_center r.limit z ht)
      (covers_outer r.limit.1 ho ht) (localizes_outer r hs ho ht)

theorem shell_limit (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hm : 0 < m) (ht : m < t)
    (hw : Weak (bulkMap μ) u x) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o m n)) :
    Tendsto (fun n => forecast r o t n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) :=
  (cubic r hs).shell ho hm ht hw hu hl

variable {v : ℕ → Mirror.Ambient ν}

theorem rim_mem_ball (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ) (hb : ∀ j, ‖v j‖ ≤ M)
    (hl : ∀ j, ∃ F, SpinLocal (Mirror.rim (1 / a j)) F ∧ v j =ᵐ[ν.val.toMeasure] F)
    (hw : Weak (bulkMap μ) (fun j => lift r j (v j)) x) (hm : 1 < m) :
    x ∈ space μ (ball 0 m) :=
  (cubic r hs).rim_mem hb hl hw hm

theorem rim_mem_unit (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hb : ∀ j, ‖v j‖ ≤ M)
    (hl : ∀ j, ∃ F, SpinLocal (Mirror.rim (1 / a j)) F ∧ v j =ᵐ[ν.val.toMeasure] F)
    (hw : Weak (bulkMap μ) (fun j => lift r j (v j)) x) :
    x ∈ space μ (ball 0 1) :=
  KernelScale.mem_ball hs one_pos fun _ hm => rim_mem_ball r hs hb hl hw hm

theorem rim_limit (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ) (hb : ∀ j, ‖v j‖ ≤ M)
    (hl : ∀ j, ∃ F, SpinLocal (Mirror.rim (1 / a j)) F ∧ v j =ᵐ[ν.val.toMeasure] F)
    (hw : Weak (bulkMap μ) (fun j => lift r j (v j)) x) (ht : 1 < t) :
    Tendsto (fun j => lift r j (Mirror.Q ν (t / a j) (v j))) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < ‖w‖}).starProjection x))) :=
  (cubic r hs).rim_limit hb hl hw ht

end StressTensor.Kernel
end
