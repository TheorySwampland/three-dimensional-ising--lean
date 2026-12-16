module

public import OSReconstruction.SCV.LocalBoundaryUniqueness
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import OSReconstruction.SCV.IdentityTheorem

/-! A local uniqueness principle for a functional with positive Fourier
support. A ball of compact real boundary tests is sufficient. First use
local distributional uniqueness on a small complex ball, then apply
the identity theorem on the connected tube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open SCV Set Filter Metric MeasureTheory
open scoped Topology

variable {m : ℕ}

private theorem tube_near (C : Set (Fin m → ℝ)) (hc : IsCone C) (hn : C.Nonempty)
    (x : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ TubeDomain C, z ∈ ball (realEmbed x) r := by
  obtain ⟨y, hy⟩ := hn
  let z (t : ℝ) : Fin m → ℂ := fun i => (x i : ℂ) + (t : ℂ) * (y i : ℂ) * Complex.I
  have ht : Tendsto z (𝓝[>] 0) (𝓝 (realEmbed x)) := by
    have h : Continuous z := by unfold z; fun_prop
    have he : z 0 = realEmbed x := by ext i; simp [z, realEmbed]
    exact he ▸ h.continuousWithinAt
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hb⟩ := (hpos.and (ht.eventually (ball_mem_nhds _ hr))).exists
  refine ⟨z t, ?_, hb⟩
  change (fun i => (z t i).im) ∈ C
  simpa [z, Pi.smul_def] using hc y hy t ht

theorem spectral_local_zero {C : Set (Fin m → ℝ)}
    (ho : IsOpen C) (hv : Convex ℝ C) (hc : IsCone C)
    (hs : IsSalientCone C) (hn : C.Nonempty)
    (T : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ] ℂ) (hp : HasFourierSupportInDualCone C T)
    (x : Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (hz : ∀ f : SchwartzMap (Fin m → ℝ) ℂ, HasCompactSupport (⇑f) →
      tsupport (⇑f) ⊆ ball x r → T (physicsFourierFlatCLM f) = 0)
    (f : SchwartzMap (Fin m → ℝ) ℂ) : T (physicsFourierFlatCLM f) = 0 := by
  let G := fourierLaplaceExtMultiDim C ho hv hc hs T
  have hg : DifferentiableOn ℂ G (TubeDomain C) :=
    fourierLaplaceExtMultiDim_holomorphic C ho hv hc hs T hp
  have hb := fourierLaplaceExtMultiDim_boundaryValue C ho hv hc hs hn T hp
  have hl := local_distributional_uniqueness_tube ho (fun t ht y hy => hc y hy t ht) x hr
    (hg.mono inter_subset_right) (fun φ hφ hφ' η hη => by
      have h := hb η hη φ
      rwa [hz φ hφ hφ'] at h)
  obtain ⟨z, hzt, hzb⟩ := tube_near C hc hn x (show 0 < r / 8 by positivity)
  have he : G =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hzb, (tubeDomain_isOpen ho).mem_nhds hzt]
      with w hw htw
    exact hl w ⟨hw, htw⟩
  have hzero := identity_theorem_SCV (tubeDomain_isOpen ho)
    ((tubeDomain_convex hv).isConnected ⟨z, hzt⟩) hg (differentiableOn_const 0) hzt he
  obtain ⟨η, hη⟩ := hn
  refine tendsto_nhds_unique (hb η hη f) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards with y
  have hi : (fun i => (y i : ℂ) + (t : ℂ) * (η i : ℂ) * Complex.I) ∈ TubeDomain C := by
    simpa [TubeDomain, Pi.smul_def] using hc η hη t ht
  exact mul_eq_zero_of_left (hzero hi) _

end UniqueCFT.GNS
end
