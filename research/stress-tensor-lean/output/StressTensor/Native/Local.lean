module

public import StressTensor.Native.Data
public import StressTensor.Kernel.Main
import StressTensor.Joint.Fusion.Bound
import UniqueCFT.Analysis.HarmonicProfile

/-! A continuum prediction on the exterior of a cube is still supported
on that cube. This follows by approximating a fixed interior input with
the magnetic lattice records. It does not require a stress limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Coupling
open Submodule KernelScale Metric Shear

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {x : Point 2} {m t : ℝ} {F : Ambient μ}

private theorem weak_of_strong {u : ℕ → MeasureTheory.Lp ℝ 2 (law μ)}
    (hu : Tendsto u atTop (𝓝 (bulkMap μ F))) :
    Kernel.Weak (bulkMap μ) u F := by
  intro G
  have h := (tendsto_const_nhds (x := bulkMap μ G)).inner (𝕜 := ℝ) hu
  rw [LinearIsometry.inner_map_map] at h
  exact h

include hs in
private theorem local_of_sample (w : Realization ν p a μ)
    (hm : 0 < m) (ht : m < t) (hF : F ∈ space μ (ball x m)) :
    (space μ {y | t < dist y x}).starProjection F ∈ space μ (ball x t) := by
  let o (n : ℕ) := roundSite (a n) x
  have ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) := Joint.round_tendsto w x
  let U n := spinSpace (w.measure n) (Kernel.inner a o m n)
  let u n := (U n).starProjection (bulkMap μ F)
  have hc := Kernel.cubic w hs
  have hu : Tendsto u atTop (𝓝 (bulkMap μ F)) := by
    have h := hc.inside ho hm (u := fun _ => bulkMap μ F) (x := F) tendsto_const_nhds
    rw [starProjection_eq_self_iff.mpr hF] at h
    exact h
  have hl : ∀ᶠ n in atTop, u n ∈ spinSpace (w.measure n) (Kernel.inner a o m n) :=
    Eventually.of_forall fun n => (U n).starProjection_apply_mem _
  have h := hc.shell ho hm ht (weak_of_strong hu)
    (hu.norm.eventually_le_const (lt_add_one _)) hl
  apply mem_ball_center w.limit hs x (hm.trans ht)
  intro R hR
  exact Kernel.localization w (hc.inside ho ((hm.trans ht).trans hR)) (weak_of_strong h)
    (h.norm.eventually_le_const (lt_add_one _))
    (Kernel.forecast_mem w o (hm.trans ht) hR u)

include hμ hs in
theorem exterior_mem (hm : 0 < m) (ht : m < t) (hF : F ∈ space μ (ball x m)) :
    (space μ {y | t < dist y x}).starProjection F ∈ space μ (ball x t) := by
  obtain ⟨_, _, ⟨w⟩⟩ := exists_realization hμ
  exact local_of_sample hs w hm ht hF

theorem profile_mem (u : Space μ) (hm : 0 < m) :
    shiftLp hμ x (profile hs u m) ∈ space μ (ball x m) := by
  apply localSpace_mono μ _ (shift_mem hμ x (profile_inside hs u hm))
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm]
  exact (UniqueCFT.norm_le_euclidean_radius _).trans_lt hy

variable (hcf : IsConformalField μ Δ) {u : Space μ}

theorem cube_local (hu : Mode hcf.1 3 u) (ht : 0 < t) :
    shiftLp hμ x (cube t (profile hcf.1 u t)) ∈ space μ (ball x t) := by
  obtain ⟨m,hm,hmt⟩ := exists_between ht
  have h := exterior_mem hμ hcf.1 hm hmt (profile_mem hμ hcf.1 (x := x) u hm)
  rw [projection_exterior hμ, shiftLp_add, neg_add_cancel, shiftLp_zero] at h
  rw [← predict_profile hμ hcf hu hm hmt.le, cube_predict]
  exact h

namespace Response

variable {hμ} (Q : Response hμ hcf.1) (V : Point 2 → ℝ → Ambient μ)

theorem stress_local (x : Point 2) (ht : 0 < t) (A : Tensor) :
    (Q.data V).stress x t A ∈ space μ (ball x t) :=
  cube_local hμ hcf (Q.W_mode hcf A) ht

end Response
end StressTensor.Native
end
