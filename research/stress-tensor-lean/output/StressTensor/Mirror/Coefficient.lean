module

public import StressTensor.Mirror.Matching
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All support radii admit the same linear coefficient. An eventual
lower bound on the calibrated channel is sufficient to recover the
sharp cubic norm factor, and no rate for the amplitude is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing
open scoped Topology

variable {ν : CriticalState} {j : Unit.Channel} {S : Finset Site}
    {F : SpinConfiguration → ℝ} {c C r δ B κ : ℝ}

theorem Matching.of_residual (hF : SpinLocal S F) (hr : 0 < r) (hδ : 0 < δ)
    (h : ∀ t : ℝ, r ≤ t → ‖forecast ν hF t - c • forecast ν j.support t‖ ≤
      C * (r/t)^(3+δ) * ‖reading ν hF‖) :
    Matching ν j F c := by
  refine ⟨reading ν hF, reading_ae ν hF, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have ht := (tendsto_rpow_neg_atTop hδ).const_mul (C * r^(3+δ) * ‖reading ν hF‖)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop r] with t hrt
  have hp := hr.trans_le hrt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hp 3)]
  refine (mul_le_mul_of_nonneg_left (h t hrt) (pow_pos hp 3).le).trans_eq ?_
  rw [Real.div_rpow hr.le hp.le, Real.rpow_add hp, Real.rpow_ofNat, Real.rpow_neg hp.le]
  have ht' : 0 < t ^ δ := Real.rpow_pos_of_pos hp _
  field_simp

private theorem cubic_bound {x y d A : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hy : 0 < y) (hl : d ≤ r ^ 3 * y) (hx : 0 ≤ x)
    (hc : |c| ≤ A*x/y) (hC : A/d ≤ C) : |c| ≤ C*r^3*x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (pow_pos hr 3).le) hx)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
  calc
    _ ≤ |c| * (r ^ 3 * y) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    _ = (|c| * y) * r ^ 3 := by ring
    _ ≤ A*x*r^3 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hy).mp hc) (pow_pos hr 3).le
    _ = _ := mul_right_comm _ _ _

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem scalar_of_compact (hb : Admissible B κ δ)
    (hl : CompactLine ν j.frame B H (leading B) (remainder B δ))
    (hy : ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν j.support t‖ ∧
      threshold B κ * ‖forecast ν j.support t‖ ≤ ‖forecast ν j.support (B*t)‖)
    (hd : ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, d ≤ t^3 * ‖forecast ν j.support t‖) :
    Nonempty (Scalar ν j (δ/2)) := by
  obtain ⟨d, hd, hlow⟩ := hd
  obtain ⟨L, hL⟩ := Matching.extension hd hlow
  have he := remainder_nonneg (zero_lt_one.trans hb.one_lt) δ
  have ha : remainder B δ < threshold B κ := by linarith only [hb.error, he]
  have hp : 0 ≤ 3 + δ/2 := by linarith only [hb.gain]
  have hproj := projection_of_compact hl hb.one_lt hp he ha hb.fit hb.gap
    j.support j.character hy
  let C₁ := tailFactor (threshold B κ) (blockRate B (3+δ/2)) / d
  let C₂ := powerFactor B (threshold B κ) (3+δ/2)
  refine ⟨L, max C₁ C₂, le_trans (powerFactor_pos hb.one_lt hb.gap).le
    (le_max_right C₁ C₂), ?_⟩
  filter_upwards [hproj, hy, hlow, inside_eventually (box 1), eventually_gt_atTop (0:ℝ)]
    with r hproj' hy' hlow' hi hr
  intro S F hF hk hs
  obtain ⟨u, hu, he'⟩ := hproj' hi S F hF hk hs
  rw [hL F u (Matching.of_residual hF hr (half_pos hb.gain) he')]
  refine ⟨cubic_bound hd hr hy'.1 hlow' (norm_nonneg _) hu (le_max_left C₁ C₂), ?_⟩
  intro t ht
  have ht' := hr.trans_le ht
  exact (he' t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (Real.rpow_nonneg (div_nonneg hr.le ht'.le) _)) (norm_nonneg _))

variable {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}

theorem cell_scalar (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hsim : Shear.Simple hμ hcf.1) (hn : P.W Native.face ≠ 0)
    (hf : IsFullScalingLimit ν p μ) (hv : Joint.MagneticFamily ν p μ z V)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : c ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ (j : Unit.Channel) (A : Unit.Cell),
      Tendsto A.radius atTop atTop → (∀ᶠ S in atTop, Character j.frame (A.value S)) →
      A.MirrorFit ν j δ) ∧
    ∀ j : Unit.Channel, (∃ d : ℝ, 0 < d ∧
      ∀ᶠ t : ℝ in atTop, d ≤ t^3 * ‖forecast ν j.support t‖) → Nonempty (Scalar ν j δ) := by
  obtain ⟨B, κ, d, hb, hl⟩ := common_block hcf hsim hn hf hv hfu hc
  have hy (j : Unit.Channel) : ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν j.support t‖ ∧
      threshold B κ * ‖forecast ν j.support t‖ ≤ ‖forecast ν j.support (B*t)‖ := by
    simpa only [channel_norm] using (hl j.frame).2
  exact ⟨d/2, half_pos hb.gain, fun j _ hr ha =>
    Unit.Cell.MirrorFit.of_compact hb hr ha (hy j) (hl j.frame).1,
    fun j => scalar_of_compact hb (hl j.frame).1 (hy j)⟩

end StressTensor.Mirror
end
