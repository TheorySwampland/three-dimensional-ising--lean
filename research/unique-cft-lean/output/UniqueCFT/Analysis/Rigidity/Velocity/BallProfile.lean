module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallCloud
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Uniform affine error near a fixed normalized configuration.
The bound on each velocity is allowed to depend on the profile.
Its contribution to the slope error vanishes with the displacement
of the normalized configuration from that profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Filter Set Metric
open scoped Topology RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {F : E → ℝ} {C ε r k : ℝ} {x y : E}

theorem build_center (q : ι → E) (z v : Cloud E ι) (hk : k ∈ Icc (1:ℝ) C)
    (hr : 0 ≤ z.1.2) (he : C * ‖z.2‖ ≤ ε) (hv : v.1.2 = -k * z.1.2)
    (h : ∀ j, Motion F C (feature q j z) (fderiv ℝ (feature q j) z v)) :
    Center F C z.1.1 (v.1.1,k) ∧ ∀ i,
      Fitted F C ε z.1.2 z.1.1 (z.1.1+z.1.2 • (q i + z.2 i)) (v.1.1,k) := by
  have h₀ := h none
  rw [feature,(center (E := E) (ι := ι)).hasFDerivAt.fderiv] at h₀
  refine ⟨⟨h₀,hk⟩,fun i => ?_⟩
  have h₁ := h (some (i,none))
  rw [feature,(perturb (E := E) i).hasFDerivAt.fderiv] at h₁
  have hδ : ‖v.2 i‖ ≤ ε := h₁.1.trans
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm z.2 i) (zero_le_one.trans (hk.1.trans hk.2))).trans he)
  have hp := h (some (i,some true))
  rw [position_derivative] at hp
  refine ⟨v.1.1 + fderiv ℝ (offset q i) z v,hp,?_,?_⟩
  · rw [add_sub_cancel_left,add_sub_cancel_left]
    exact h (some (i,some false))
  rw [add_sub_cancel_left,add_sub_cancel_left,offset_derivative,hv,neg_mul,neg_smul,
    smul_smul,add_assoc,neg_add_cancel,add_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,
    mul_comm]
  exact mul_le_mul_of_nonneg_right hδ hr

theorem build (q : ι → E) (z v : Cloud E ι) (hk : k ∈ Icc (1:ℝ) C)
    (hr : 0 ≤ z.1.2) (he : C * ‖z.2‖ ≤ ε) (hv : v.1.2 = -k * z.1.2)
    (h : ∀ j, Motion F C (feature q j z) (fderiv ℝ (feature q j) z v)) :
    Fits F C ε z.1.2 z.1.1 (fun i => q i + z.2 i) :=
  ⟨(v.1.1,k),build_center q z v hk hr he hv h⟩

variable [FiniteDimensional ℝ E]

theorem local_profile (hs : Simultaneous (Cloud E ι)) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) (q : ι → E) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:E × ℝ),q), 0 ≤ z.1.2 → Fits F C ε z.1.2 z.1.1 z.2 := by
  obtain ⟨C,hC,h⟩ := observations hs (feature q) radius (feature_analytic q)
    (feature_zero q) hF hz hn
  let d := fun z : Cloud E ι => (z.1,z.2-q)
  have hd : Continuous d := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hd' := hd.tendsto' ((0:E × ℝ),q) 0 (by simp [d])
  have hv : ∀ᶠ z in 𝓝 (0:Cloud E ι), C * ‖z.2‖ ≤ ε :=
    (continuous_const.mul continuous_snd.norm).continuousAt.tendsto.eventually_le_const
      (show C * ‖(0:Cloud E ι).2‖ < ε by simpa using hε)
  refine ⟨C,hC,?_⟩
  filter_upwards [hd'.eventually h,hd'.eventually hv] with z h₁ h₂ hr
  obtain ⟨v,k,hk,hk',hm⟩ := h₁
  have hb := build q (d z) v hk hr h₂ hk' hm
  simpa only [d,Pi.sub_apply,add_sub_cancel] using hb

end UniqueCFT.Rigidity.Velocity.Ball
end
