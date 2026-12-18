module

public import StressTensor.Local.Rotate
public import StressTensor.Local.Weight
import UniqueCFT.Observation.Entropy.Parameter
import Mathlib.Tactic.Ring

/-! A screened extra channel. The old law weights the inner observation
and the remote test simultaneously. Separation is used only to compare
the tilted first absolute moment with the original one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open QFTModel.Ising3D MeasureTheory QFTInfra.Foundation
open UniqueCFT.Entropy UniqueCFT.Mixing UniqueCFT.Observation
open UniqueCFT.Entropy.Transfer (pair)
open UniqueCFT.Observation.Mixture
open StressTensor.Affine (Space State prior signal direction stencil)
open Screen

variable {ν : CriticalState} {D I T : Finset Site} {G : SpinConfiguration → ℝ}
    {b c : Site → ℝ} {C ε A : ℝ}

theorem likelihood_local (D : Finset Site) (b : Site → ℝ) (y : Space D) :
    SpinLocal D (likelihood D b y) :=
  fun σ τ h => congrArg (fun s => Gaussian.kernel s y) (Affine.signal_reads D b σ τ h)

namespace Upgrade
variable (h : Upgrade D I b c)

include h in
theorem extra_local (y : Space D) :
    SpinLocal I (likelihood D (extra b c) y) := by
  intro σ τ he
  apply congrArg (fun v => Gaussian.kernel v y)
  ext i
  by_cases hi : (i : Site) ∈ I
  · simp [Affine.rawSignal, spinValue, he _ hi]
  simp [Affine.rawSignal, h.extra_zero i hi]

def new (D : Finset Site) (c : Site → ℝ) := liftPair (signal D c)

theorem joint_kernel (y : Joint D) (σ : SpinConfiguration) :
    Gaussian.kernel (new D c (readPattern (stencil D) σ)) y =
      likelihood D (extra b c) (Gaussian.split h.split y).2 σ * likelihood D b (retained h.split y) σ := by
  rw [Gaussian.kernel_split h.split]
  change Gaussian.kernel (exterior h.split (new D c) _) _ *
    Gaussian.kernel (interiorSignal h.split (new D c) _) _ = _
  rw [new, h.signal_old, h.signal_extra, Affine.signal_read, Affine.signal_read, mul_comm]
  rfl

theorem update_ratio (ν : CriticalState) (hg : SpinLocal T G) (y : Joint D) :
    let L := likelihood D b (retained h.split y)
    let F := likelihood D (extra b c) (Gaussian.split h.split y).2
    update h.split (prior ν D) (new D c) (projected ν D T G) y =
      ((∫ σ, (F σ * G σ) * L σ ∂ν.val.toMeasure) / ∫ σ, F σ * L σ ∂ν.val.toMeasure) -
      ((∫ σ, G σ * L σ ∂ν.val.toMeasure) / ∫ σ, L σ ∂ν.val.toMeasure) := by
  dsimp only [update, Pi.sub_apply, Function.comp_apply]
  rw [posterior_formula ν D _ hg, posterior_formula ν D _ hg]
  have ho : exterior h.split (new D c) = signal D b := h.signal_old
  simp only [h.joint_kernel, ho, Affine.signal_read, likelihood, ← mul_assoc]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

private theorem ratio_le {P Q r s t d g : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hd : 0 ≤ d) (h : |r * P - Q * s| ≤ d * Q * t) (ht : t ≤ C * P * g) :
    |r / Q - s / P| ≤ C * g * d := by
  rw [div_sub_div _ _ hq.ne' hp.ne', abs_div, abs_of_pos (mul_pos hq hp), div_le_iff₀ (mul_pos hq hp)]
  exact h.trans ((mul_le_mul_of_nonneg_left ht (mul_nonneg hd hq.le)).trans_eq (by ring))

theorem update_le {d : Space D → ℝ} (hd : ∀ y, 0 ≤ d y) (hs : RelativeBound ν D b I T d)
    (ho : CrossRatioBound (pair ν.val D T) C) (hg : SpinLocal T G) (y : Joint D) :
    |update h.split (prior ν D) (new D c) (projected ν D T G) y| ≤
      (C * (∫ σ, |G σ| ∂ν.val.toMeasure)) * d (retained h.split y) := by
  let L := likelihood D b (retained h.split y)
  let F := likelihood D (extra b c) (Gaussian.split h.split y).2
  have hp : 0 < ∫ σ, L σ ∂ν.val.toMeasure := by
    have he := density_pos (prior ν D) (signal D b) (Affine.prior_nonneg ν D)
      (Affine.prior_total ν D) (retained h.split y)
    rw [density_prior] at he
    simpa only [L, likelihood, Affine.signal_read] using he
  have hq : 0 < ∫ σ, F σ * L σ ∂ν.val.toMeasure := by
    have he := density_pos (prior ν D) (new D c) (Affine.prior_nonneg ν D)
      (Affine.prior_total ν D) y
    rw [density_prior] at he
    simpa only [h.joint_kernel] using he
  rw [h.update_ratio ν hg]
  exact ratio_le hp hq (hd _)
    (hs _ F G (h.extra_local _) hg (fun _ => (Gaussian.kernel_pos _ _).le))
    (integral_mul_le ho (likelihood_local D b _) hg (fun _ => (Gaussian.kernel_pos _ _).le))

include h in
/-- A single precision increment at full visibility. The test on a
remote finite record may be signed and has only its first moment charged. -/
theorem mean_score_le (hg : SpinLocal T G) (hC : 0 ≤ C)
    (ho : CrossRatioBound (pair ν.val D T) C) (hb : Screened ν D b I T ε)
    {u : Site → Point 2} {γ : Site → ℝ}
    (hs : L2Bound (reportLaw (prior ν D) (signal D c)) (Affine.score ν D c u γ) A) :
    |(∫ σ, Affine.meanScore ν D c u γ Finset.univ σ * G σ ∂ν.val.toMeasure) -
      (∫ σ, Affine.meanScore ν D b u γ Finset.univ σ * G σ ∂ν.val.toMeasure)| ≤
      A * C * ε * ∫ σ, |G σ| ∂ν.val.toMeasure := by
  obtain ⟨d, hpos, hd, hd'⟩ := hb
  let r := C * (∫ σ, |G σ| ∂ν.val.toMeasure)
  have hr : 0 ≤ r := mul_nonneg hC (integral_nonneg fun _ => abs_nonneg _)
  have hd₁ : L2Bound (reportLaw (prior ν D) (exterior h.split (liftPair (signal D c))))
      (fun y => r * d y) (r * ε) := by
    rw [h.signal_old]
    simpa only [abs_of_nonneg hr] using hd.const_mul r
  have hn := change_two_splits (fullSplit D) (prior ν D) (liftPair (signal D c))
    (liftPair (direction D c u γ)) (projected ν D T G)
    (Affine.prior_nonneg ν D) (Affine.prior_total ν D) h.split
    (fun _ => rfl) (fun _ => rfl) hs hd₁ (h.update_le hpos hd' ho hg)
  rw [h.signal_old, h.direction_old] at hn
  rw [score_pair ν D c u γ hg, score_pair ν D b u γ hg]
  exact hn.trans_eq (by unfold r; ring)

end Upgrade
end StressTensor.Local
end
