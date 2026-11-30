module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Finset.Max

/-! Uniform holomorphic disks for a periodic real trace. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Function Metric Set
open scoped Topology

private theorem exists_bounded_disk_of_germ {h : ℝ → ℂ} {t : ℝ} {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F (t : ℂ)) (htrace : ∀ᶠ s : ℝ in 𝓝 t, F s = h s) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      DifferentiableOn ℂ F (ball (t : ℂ) r) ∧
      (∀ z ∈ ball (t : ℂ) r, ‖F z‖ ≤ B) ∧
      ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → F s = h s := by
  have hdiff := Complex.analyticAt_iff_eventually_differentiableAt.mp hF
  have hnorm : ∀ᶠ z in 𝓝 (t : ℂ), ‖F z‖ < ‖F (t : ℂ)‖ + 1 :=
    hF.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨rC, hrC, hC⟩ := Metric.mem_nhds_iff.mp (hdiff.and hnorm)
  obtain ⟨rR, hrR, hR⟩ := Metric.mem_nhds_iff.mp htrace
  let r := min rC rR
  refine ⟨r, lt_min hrC hrR, ‖F (t : ℂ)‖ + 1, by positivity, ?_, ?_, ?_⟩
  · intro z hz
    exact (hC (ball_subset_ball (min_le_left rC rR) hz)).1.differentiableWithinAt
  · intro z hz
    exact (hC (ball_subset_ball (min_le_left rC rR) hz)).2.le
  · intro s hs
    apply hR
    have hs' : s ∈ ball t r := by simpa only [mem_ball, Complex.isometry_ofReal.dist_eq] using hs
    exact ball_subset_ball (min_le_right rC rR) hs'

private theorem exists_uniform_disks_on_period {h : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hlocal : ∀ t : ℝ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F (t : ℂ) ∧
      ∀ᶠ s : ℝ in 𝓝 t, F s = h s) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball (t : ℂ) r) ∧
      (∀ z ∈ ball (t : ℂ) r, ‖F z‖ ≤ B) ∧
      ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → F s = h s := by
  classical
  choose F hF htrace using hlocal
  choose r hr B hB hdiff hnorm heq using fun t => exists_bounded_disk_of_germ (hF t) (htrace t)
  let U (t : ℝ) := ball t (r t / 2)
  have hcover : Icc 0 T ⊆ ⋃ t : ℝ, U t := by
    intro t _
    exact mem_iUnion.mpr ⟨t, mem_ball_self (half_pos (hr t))⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  have hcover' (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ a ∈ S, t ∈ U a := by
    simpa only [mem_iUnion, exists_prop] using hS ht
  obtain ⟨a, ha, _⟩ := hcover' 0 ⟨le_rfl, hT.le⟩
  obtain ⟨aMin, _, hMin⟩ := S.exists_min_image r ⟨a, ha⟩
  obtain ⟨aMax, _, hMax⟩ := S.exists_max_image B ⟨a, ha⟩
  refine ⟨r aMin / 2, half_pos (hr aMin), B aMax, hB aMax, fun t ht => ?_⟩
  obtain ⟨b, hb, hbU⟩ := hcover' t ht
  have hdist : dist (t : ℂ) (b : ℂ) < r b / 2 := by
    simpa only [Complex.isometry_ofReal.dist_eq] using mem_ball.mp hbU
  have hsub : ball (t : ℂ) (r aMin / 2) ⊆ ball (b : ℂ) (r b) := by
    intro z hz
    apply mem_ball.mpr
    have hz' := mem_ball.mp hz
    have hre := hMin b hb
    linarith only [dist_triangle z (t : ℂ) (b : ℂ), hz', hdist, hre]
  exact ⟨F b, (hdiff b).mono hsub,
    fun z hz => (hnorm b z (hsub hz)).trans (hMax b hb), fun s hs => heq b s (hsub hs)⟩

/-- A periodic real trace admitting holomorphic germs has holomorphic disks of
uniform radius and bound about every real center. -/
theorem exists_uniform_disks_of_periodic_germs {h : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hp : Periodic h T) (hlocal : ∀ t : ℝ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F (t : ℂ) ∧
      ∀ᶠ s : ℝ in 𝓝 t, F s = h s) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ t : ℝ, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball (t : ℂ) r) ∧
      (∀ z ∈ ball (t : ℂ) r, ‖F z‖ ≤ B) ∧
      ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → F s = h s := by
  obtain ⟨r, hr, B, hB, hbase⟩ := exists_uniform_disks_on_period hT hlocal
  refine ⟨r, hr, B, hB, fun t => ?_⟩
  let k := toIcoDiv hT 0 t
  let t₀ := t - k • T
  have ht₀ : t₀ ∈ Icc 0 T := by
    rw [show t₀ = toIcoMod hT 0 t from self_sub_toIcoDiv_zsmul hT 0 t]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico' hT t)
  obtain ⟨F, hF, hnorm, htrace⟩ := hbase t₀ ht₀
  let τ (z : ℂ) : ℂ := z - ((k • T : ℝ) : ℂ)
  have hmaps : MapsTo τ (ball (t : ℂ) r) (ball (t₀ : ℂ) r) := by
    intro z hz
    simpa only [mem_ball, τ, t₀, Complex.ofReal_sub, dist_sub_right] using hz
  have hτ : Differentiable ℂ τ := by
    unfold τ
    fun_prop
  refine ⟨F ∘ τ, hF.comp hτ.differentiableOn hmaps, fun z hz => hnorm _ (hmaps hz), ?_⟩
  intro s hs
  have hs' : ((s - k • T : ℝ) : ℂ) ∈ ball (t₀ : ℂ) r := by
    simpa only [τ, Complex.ofReal_sub] using hmaps hs
  simpa only [comp_apply, τ, Complex.ofReal_sub] using (htrace _ hs').trans (hp.sub_zsmul_eq k)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
