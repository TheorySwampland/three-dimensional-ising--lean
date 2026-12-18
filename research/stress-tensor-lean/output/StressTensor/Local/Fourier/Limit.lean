module

public import StressTensor.Local.Fourier.Exact
public import StressTensor.Local.Fourier.Moving

/-! The actual site displacement converges, against the bounded sine
test, to the negative divergence of the affine flux plus its gain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {M : ℕ} {φ : RealTest}

theorem changed_tendsto (v : Fin 3 → RealTest) (γ : ℝ) (φ : RealTest) :
    Tendsto (fun a => changed a v γ φ) (𝓝[>] 0) (𝓝 (wardTest 0 v φ + γ • φ)) := by
  have ht := (tendsto_finsetSum Finset.univ fun d _ =>
    Ward.central_tendsto d (Ward.flux v φ d)).add_const (γ • φ)
  simpa only [changed, Ward.discreteTest, wardTest, divergence, Ward.flux,
    Finset.sum_neg_distrib, zero_div, zero_smul, add_zero] using ht

theorem changed_support (v : Fin 3 → RealTest) (γ : ℝ)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∉ closedBall (0:Point 2) (M+1:ℝ),
      (changed a v γ φ - (wardTest 0 v φ + γ • φ)) x = 0 := by
  have hflux (d : Fin 3) : tsupport (Ward.flux v φ d : Point 2 → ℝ) ⊆ closedBall 0 M := by
    rw [show (Ward.flux v φ d : Point 2 → ℝ) = _ from funext (Ward.flux_apply v φ d)]
    exact tsupport_mul_subset_right.trans fun _ hx => mem_closedBall.mpr (by
      rw [dist_zero_right]; exact (hφ hx).le)
  filter_upwards [self_mem_nhdsWithin,
    (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually_le_const
      zero_lt_one] with a ha ha' x hx
  have he (d : Fin 3) := Ward.central_support a (by rwa [abs_of_pos ha]) d
    (Ward.flux v φ d) (hflux d) x hx
  simp only [changed, Ward.discreteTest, wardTest, divergence, zero_div, zero_smul, add_zero,
    add_sub_add_right_eq_sub, sub_apply, sum_apply, neg_apply, he, Finset.sum_neg_distrib]
  simp only [Ward.flux, sub_self]

theorem changed_pairing (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (v : Fin 3 → RealTest) (γ : ℝ)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)})
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun s : ℕ => pairing (rescaledFieldLaw ν (s:ℝ)⁻¹ (z (s:ℝ)⁻¹))
      (c s • φ) (changed (s:ℝ)⁻¹ v γ φ)) atTop
      (𝓝 (pairing μ φ (wardTest 0 v φ + γ • φ))) := by
  let G := wardTest 0 v φ + γ • φ
  let a := fun s : ℕ => (s:ℝ)⁻¹
  let P := fun s : ℕ => rescaledFieldLaw ν (a s) (z (a s))
  have hd : Tendsto (fun x => changed x v γ φ - G) (𝓝[>] 0) (𝓝 0) := by
    simpa only [G, sub_self] using (changed_tendsto v γ φ).sub_const G
  have h₁ := ((square_zero hl hd (by positivity) (changed_support v γ hφ)).comp mesh).sqrt
  have h₂ := (hc.sub_const 1).abs.mul (((square_limit hl φ).add (square_limit hl G)).comp mesh)
  have hb := h₁.add h₂
  rw [Real.sqrt_zero, sub_self, abs_zero, zero_mul, zero_add] at hb
  have he : Tendsto (fun s => pairing (P s) (c s • φ) (changed (a s) v γ φ) -
      pairing (P s) φ G) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hb
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hi := Ward.rescaled_integrable ν (show 0 < a s by unfold a; positivity) (z (a s))
    exact (abs_sub_le _ (pairing (P s) (c s • φ) G) _).trans
      (add_le_add (direction_error hi _ _ _) (phase_error hi _ _ _))
  simpa only [P, a, G, Function.comp_apply, sub_add_cancel, zero_add] using
    he.add ((pairing_limit hl φ G).comp mesh)

end StressTensor.Local.Fourier
end
