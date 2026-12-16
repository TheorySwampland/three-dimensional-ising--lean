module

public import UniqueCFT.Model.Loop.ProbeContact
public import UniqueCFT.Model.Loop.RollCompact
public import UniqueCFT.Entropy.Roll.CollarProbe

/-! The full conditioning disk and its two probe windows are fixed at
radius one. Arbitrary bounded log-scale shifts therefore turn eventual
pointwise smallness of this payment into one common mesh threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Real Set Metric Filter Entropy Entropy.Sweep Entropy.Pulse Geometry.Collar.Probe GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α ε : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

private theorem uniform_shift {P : ℕ → ℝ → Prop}
    (h : ∀ v : ℕ → ℝ, ∀ B : ℝ, (∀ j, |v j| ≤ B) → ∀ᶠ j in atTop, P j (v j))
    {B : ℝ} (hb : 0 ≤ B) : ∀ᶠ j in atTop, ∀ x : ℝ, |x| ≤ B → P j x := by
  have he (j : ℕ) : ∃ z : ℝ, |z| ≤ B ∧ (P j z → ∀ x, |x| ≤ B → P j x) := by
    by_cases hp : ∀ x : ℝ, |x| ≤ B → P j x
    · exact ⟨0,by simpa using hb,fun _ => hp⟩
    push Not at hp
    obtain ⟨z,hz,hp⟩ := hp
    exact ⟨z,hz,fun hj => (hp hj).elim⟩
  choose v hv he using he
  filter_upwards [h v B hv] with j hj
  exact he j hj

theorem collar_uniform (f : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (ht : ∀ v, FixedArmLimit hμ hR α v → ProbeContact hμ hR v) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ {δ ℓ}, Short 1 b δ ℓ → 0 < ℓ →
      ∀ᶠ j in atTop, ∀ v ∈ Icc (-1:ℝ) 1, ∀ r ∈ Icc (7/8:ℝ) (9/8),
        Roll.probeFee (planeEntropy ν) (exp (t j + v)*r) b δ ℓ ≤ ε*ℓ*b := by
  filter_upwards [f.probe_reading hα hε] with b hb δ ℓ g hℓ
  let B := 1 + (|log (7/8)| + |log (9/8)|)
  have he : ∀ᶠ j in atTop, ∀ z : ℝ, |z| ≤ B →
      Roll.probeFee (planeEntropy ν) (exp (t j + z)) b δ ℓ ≤ ε*ℓ*b := by
    apply uniform_shift (B := B) _ (by unfold B; positivity)
    intro v C hv
    obtain ⟨U,V,e,hu⟩ := hb g hℓ _ (ht _ (f.bounded_shift hα v C hv))
    filter_upwards [hu] with j hj
    exact (Curve.reading_mono (planeStripEntropy ν).submod (exp_pos _) (window_ball _ _)
      (Roll.window_reserve _ _ _) (Roll.window_crown g)
      e.windows.left_window e.windows.right_window e.windows.gap e.left e.right).trans hj.le
  filter_upwards [he] with j hj v hv r hr
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hv' : |v| ≤ 1 := abs_le.mpr hv
  have hl : |log r| ≤ |log (7/8)| + |log (9/8)| := by
    have ha := log_le_log (by norm_num : (0:ℝ) < 7/8) hr.1
    have hb := log_le_log hr' hr.2
    exact abs_le.mpr ⟨by linarith only [ha,neg_le_abs (log (7/8)),abs_nonneg (log (9/8))],
      by linarith only [hb,le_abs_self (log (9/8)),abs_nonneg (log (7/8))]⟩
  have hu := hj (v+log r) ((abs_add_le _ _).trans (add_le_add hv' hl))
  rwa [← add_assoc,exp_add _ (log r),exp_log hr'] at hu

end UniqueCFT.FixedArmLimit
end
