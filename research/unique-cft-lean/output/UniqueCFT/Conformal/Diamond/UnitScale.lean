module

public import UniqueCFT.Conformal.Diamond.AlgebraScale
public import UniqueCFT.Conformal.Diamond.UnitCondition
public import UniqueCFT.Conformal.Diamond.Vacuum

/-! One fixed profile gives all small-radius bounds. Modular covariance
transports the derivative of a translated field without any further
uniform graph hypotheses at shrinking radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {M : ℝ → ModularAction (GNS.space R)} {p : Profile} {L : ℝ}
    {K : Point 2 → Point 2 → GNS.space R}

theorem profileWindow_modular (hR : IsWightmanReconstruction μ R)
    (hs : IsScaleCovariant μ Δ) (p : Profile) (K : Point 2 → Point 2 → GNS.space R) (c : ℝ) :
    ∃ B : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖centered (profileWindow hR hs p K h).r.K (c*h) 0‖ ≤ B * h ^ (-Δ) := by
  refine ⟨‖centered K c 0‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [profileWindow_reading hR hs p K hh, widthReading, Reading.centered_rescale,
    mul_div_cancel_right₀ _ hh.ne', smul_zero]
  exact (norm_changeWidth hR hs hh (centered K c 0)).le

private theorem profileWindow_derivative (ho : OrbitScale hR hs M)
    (hd : ∀ S : ℝ, 0 < S → L < 2*S → ∀ x : Point 2,
      HasDerivAt (fun t => (M S).V t (GNS.translation R x (GNS.one R p.test)))
        (GNS.translation R x (centered K S (-x))) 0)
    {s h : ℝ} (h₀ : 0 < s) (hh : 0 < h) (hL : L*h < 2*s) (x : Point 2) :
    let w := profileWindow hR hs p K h
    HasDerivAt (fun t => (M s).V t (w.U x w.v)) (w.U x (centered w.r.K s (-x))) 0 := by
  have hq : L < 2*(s/h) := by rw [← mul_div_assoc]; exact (lt_div_iff₀ hh).mpr hL
  have hd' := (changeWidth hR hs h).hasFDerivAt.comp_hasDerivAt 0
    (hd (s/h) (div_pos h₀ hh) hq (h⁻¹ • x))
  have hv (t : ℝ) (ξ : GNS.space R) :
      (M s).V t (changeWidth hR hs h ξ) = changeWidth hR hs h ((M (s/h)).V t ξ) := by
    simpa only [div_mul_cancel₀ _ hh.ne'] using ho (s/h) h (div_pos h₀ hh) hh t ξ
  change HasDerivAt (fun t => (M s).V t (GNS.translation R x (profileWindow hR hs p K h).v))
    (GNS.translation R x (centered (profileWindow hR hs p K h).r.K s (-x))) 0
  simp only [profileWindow_reading hR hs p K hh, profileWindow_source hR hs p K hh,
    widthReading, Reading.centered_rescale, ContinuousLinearMap.coe_coe, smul_neg,
    changeWidth_translation hR hs hh, hv]
  exact hd'

/-- The ratio c can be fixed once, independently of the width and
the outer diamond. -/
theorem UnitCondition.windows (h : UnitCondition hR hs M p L) (ho : OrbitScale hR hs M) :
    ∃ (u : ℝ → Window (GNS.space R)) (c : ℝ), ProfileOrbit R p u Δ ∧
      ∀ s : ℝ, 0 < s → WindowControl u Δ (M s) s c := by
  obtain ⟨K, hk, hd⟩ := h
  let c := |L| + 1
  have hc : 0 < c := by unfold c; positivity
  have hL : L < 2*c := by unfold c; linarith [le_abs_self L, abs_nonneg L]
  refine ⟨profileWindow hR hs p K, c, profileWindow_orbit _ _ _ _, fun s hs₀ =>
    ⟨hs₀, hc, standardWindow_energy hR hs p _, profileWindow_modular hR hs p K c, ?_⟩⟩
  have ht : Tendsto (fun h : ℝ => L*h) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero L)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by positivity : 0 < 2*s))]
    with h (hh : 0 < h) (hh' : L*h < 2*s)
  refine ⟨L*h, ?_, hh', ?_, profileWindow_derivative ho hd hs₀ hh hh'⟩
  · rw [profileWindow_reading hR hs p K hh]
    exact hk.rescale _ hh
  · rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hL hh

end UniqueCFT.Diamond
end
