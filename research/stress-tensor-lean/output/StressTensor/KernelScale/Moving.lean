module

public import StressTensor.KernelScale.Center
public import StressTensor.KernelScale.Squeeze
public import StressTensor.Kernel.Transfer

/-! Weak-to-strong shell transfer at arbitrary converging physical radii.
Neither integer rounding nor a choice of monotone radii is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {b t M Δ : ℝ}
    {u : ℕ → Lp ℝ 2 (law μ)} {x : Lp ℝ 2 μ.toMeasure}
    {r : Realization ν p a μ} {s : ℕ → ℝ}

theorem moving_forecast (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hb : 0 < b) (ht : b < t)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o b n))
    (hf : ∀ y : ℝ, b < y → Tendsto (fun n => forecast r o y n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | y < dist w z}).starProjection x))))
    (h : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => forecast r o (s n) n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) := by
  let G (y : ℝ) := bulkMap μ ((space μ {w | y < dist w z}).starProjection x)
  have hc : ContinuousAt G t := ((bulkMap μ).continuous.tendsto _).comp
    (KernelScale.tendsto_exterior_center r.limit hs (hb.trans ht) (tendsto_const_nhds (x := z))
      (show Tendsto (fun y : ℝ => y) (𝓝 t) (𝓝 t) from tendsto_id) (tendsto_const_nhds (x := x)))
  refine limit_of_shell_comparison (F := fun y n => forecast r o y n (u n)) ht hc hf ?_ h
  intro l v hl' _ _
  filter_upwards [hl] with n hn m hm hv
  exact shell_comparison r hn hl'.le hm hv

theorem Cubic.moving_shell (h : Cubic r) (hs : IsScaleCovariant μ Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hb : 0 < b) (ht : b < t)
    (hw : Weak (bulkMap μ) u x) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o b n))
    (ht' : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => forecast r o (s n) n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) :=
  moving_forecast r hs hb ht hl (fun _ he => h.shell ho hb he hw hu hl) ht'

theorem Cubic.moving_layers (h : Cubic r) (hs : IsScaleCovariant μ Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hb : 0 < b) (ht : b < t)
    (hw : Weak (bulkMap μ) (fun n => forecast r o b n (u n)) x)
    (hu : ∀ᶠ n in atTop, ‖forecast r o b n (u n)‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o b n))
    (ht' : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => forecast r o (s n) n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) :=
  moving_forecast r hs hb ht hl (fun _ he => h.layers ho hb he hw hu hl) ht'

theorem Cubic.moving_rim_limit (h : Cubic r) (hs : IsScaleCovariant μ Δ)
    {v : ℕ → Mirror.Ambient ν} (hb : ∀ j, ‖v j‖ ≤ M)
    (hl : ∀ j, ∃ F, SpinLocal (Mirror.rim (1 / a j)) F ∧ v j =ᵐ[ν.val.toMeasure] F)
    (hw : Weak (bulkMap μ) (fun j => lift r j (v j)) x) (ht : 1 < t)
    (ht' : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun j => lift r j (Mirror.Q ν (s j / a j) (v j))) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < ‖w‖}).starProjection x))) := by
  obtain ⟨m, hm, hmt⟩ := exists_between ht
  have hp := h.moving_shell hs (zero_center a) (one_pos.trans hm) hmt hw
    (Eventually.of_forall fun n => ((lift r n).norm_map _).trans_le (hb n)) (rim_local r hl hm) ht'
  simp only [dist_zero_right] at hp
  refine hp.congr fun j => ?_
  obtain ⟨F, hf, hv⟩ := hl j
  exact lift_Q r j (s j / a j) hf hv

end StressTensor.Kernel
end
