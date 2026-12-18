module

public import StressTensor.Kernel.Layer
public import StressTensor.KernelScale.Main
import Mathlib.Tactic.Linarith

/-! Transfer for all pairs of concentric cubes, simultaneously on one
magnetic realization. In particular a single extracted input limit works
for every larger radius, without selecting further subsequences. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {b m t M : ℝ}
    {u : ℕ → Lp ℝ 2 (law μ)} {x : Lp ℝ 2 μ.toMeasure}

structure Cubic (r : Realization ν p a μ) : Prop where
  inside : ∀ {o : ℕ → Site} {z : Point 2},
    Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z) →
    ∀ {m : ℝ}, 0 < m → Records r (inner a o m) (ball z m)
  outside : ∀ {o : ℕ → Site} {z : Point 2},
    Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z) →
    ∀ {t : ℝ}, 0 < t → Records r (outer a o t) {w | t < dist w z}

variable {r : Realization ν p a μ}

theorem Cubic.shell (h : Cubic r)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hm : 0 < m) (ht : m < t)
    (hw : Weak (bulkMap μ) u x) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o m n)) :
    Tendsto (fun n => forecast r o t n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) :=
  shell_of_records r ho hm ht (h.inside ho hm) (h.outside ho (hm.trans ht)) hw hu hl

/-- A probe may have divergent ordinary variance. Only its prediction
at the inner radius b is required to have bounded second moment. -/
theorem Cubic.layers (h : Cubic r)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hb : 0 < b) (ht : b < t)
    (hw : Weak (bulkMap μ) (fun n => forecast r o b n (u n)) x)
    (hu : ∀ᶠ n in atTop, ‖forecast r o b n (u n)‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o b n)) :
    Tendsto (fun n => forecast r o t n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) := by
  obtain ⟨s, hs, hs'⟩ := exists_between ht
  exact transfer_layers r ho hb hs hs' (h.inside ho (hb.trans hs))
    (h.outside ho (hb.trans ht)) hw hu hl

theorem zero_center (a : ℕ → ℝ) :
    Tendsto (fun n => latticePoint (a n) (0 : Site)) atTop (𝓝 (0 : Point 2)) := by
  have he (n : ℕ) : latticePoint (a n) (0 : Site) = 0 := by ext i; simp [latticePoint]
  simp only [he, tendsto_const_nhds]

variable {v : ℕ → Mirror.Ambient ν}

/-- The unit shell is inside every slightly enlarged physical cube
eventually. This includes all ties from taking integer parts. -/
theorem rim_local (r : Realization ν p a μ)
    (hl : ∀ j, ∃ F, SpinLocal (Mirror.rim (1 / a j)) F ∧ v j =ᵐ[ν.val.toMeasure] F)
    (hm : 1 < m) :
    ∀ᶠ n in atTop, lift r n (v n) ∈
      spinSpace (r.measure n) (inner a (fun _ => 0) m n) := by
  filter_upwards [surface_subset r.limit.1 (fun _ => 0) one_pos hm] with n hn
  obtain ⟨F, hf, hv⟩ := hl n
  exact lift_mem r n (hf.mono hn) hv

theorem Cubic.rim_mem (h : Cubic r) (hb : ∀ j, ‖v j‖ ≤ M)
    (hl : ∀ j, ∃ F, SpinLocal (Mirror.rim (1 / a j)) F ∧ v j =ᵐ[ν.val.toMeasure] F)
    (hw : Weak (bulkMap μ) (fun j => lift r j (v j)) x) (hm : 1 < m) :
    x ∈ space μ (ball 0 m) :=
  localization r (h.inside (zero_center a) (one_pos.trans hm)) hw
    (Eventually.of_forall fun n => ((lift r n).norm_map _).trans_le (hb n)) (rim_local r hl hm)

theorem Cubic.rim_limit (h : Cubic r) (hb : ∀ j, ‖v j‖ ≤ M)
    (hl : ∀ j, ∃ F, SpinLocal (Mirror.rim (1 / a j)) F ∧ v j =ᵐ[ν.val.toMeasure] F)
    (hw : Weak (bulkMap μ) (fun j => lift r j (v j)) x) (ht : 1 < t) :
    Tendsto (fun j => lift r j (Mirror.Q ν (t / a j) (v j))) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < ‖w‖}).starProjection x))) := by
  obtain ⟨s, hs, hs'⟩ := exists_between ht
  have hpred := h.shell (zero_center a) (one_pos.trans hs) hs' hw
    (Eventually.of_forall fun n => ((lift r n).norm_map _).trans_le (hb n)) (rim_local r hl hs)
  simp only [dist_zero_right] at hpred
  refine hpred.congr fun j => ?_
  obtain ⟨F, hf, hv⟩ := hl j
  exact lift_Q r j (t / a j) hf hv

end StressTensor.Kernel
end
