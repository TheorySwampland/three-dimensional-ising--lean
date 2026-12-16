module

public import UniqueCFT.Lattice.Report.Lift.Paired
public import UniqueCFT.Lattice.Report.Restart.Contractive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint sampling on one spin configuration records all cross
moments of the conditional means, also for overlapping cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Restart
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {μ : FieldLaw} {K H : Kernel P.menu.A}
    {W V : ∀ j, Allowed P (s j)}

namespace Paired

variable (h : Paired s W V μ K H)

include h

theorem at_zero (b c : P.menu.A) :
    Tendsto (fun j => ∫ σ, (((W j).copies 0).kernel σ).mass b *
      (((V j).copies 0).kernel σ).mass c ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, (K X).mass b * (H X).mass c ∂μ.toMeasure)) := by
  have he : latticePoint 1 0 = 0 := by ext; simp [latticePoint]
  simpa only [Instrument.likelihood,record,Finset.prod_singleton,he,Coupling.shift_zero,
    FunLike.coe_one,Pi.one_apply,one_mul] using
    h {0} {0} (fun _ => b) (fun _ => c) 1

theorem pair_pos (b c : P.menu.A) :
    0 < ∫ X, (K X).mass b * (H X).mass c ∂μ.toMeasure := by
  have hp := half_pos P.menu.pos
  apply (mul_pos hp hp).trans_le
  apply ge_of_tendsto' (h.at_zero b c)
  intro j
  let U := ((W j).copies 0).together ((V j).copies 0)
  have ht (σ : SpinConfiguration) : P.menu.floor/2 * (P.menu.floor/2) ≤
      (U.kernel σ).mass (b,c) :=
    mul_le_mul ((W j).lower _ b) ((V j).lower _ c) hp.le
      (((W j).copies 0).kernel σ |>.positive b).le
  simpa only [integral_const,probReal_univ,one_smul] using!
    integral_mono (integrable_const _) ((U.locality (b,c)).integrable ν.val) ht

theorem pair_integrable (b c : P.menu.A) :
    Integrable (fun X => (K X).mass b * (H X).mass c) μ.toMeasure := by
  by_contra hn
  exact (h.pair_pos b c).ne' (integral_undef hn)

theorem pair_test (f : P.menu.A × P.menu.A → ℝ) :
    Tendsto (fun j => ∫ σ, ((((W j).copies 0).kernel σ).pair
      (((V j).copies 0).kernel σ)).mean f ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, ((K X).pair (H X)).mean f ∂μ.toMeasure)) := by
  let U j := ((W j).copies 0).together ((V j).copies 0)
  have he (j) : (∫ σ, ((((W j).copies 0).kernel σ).pair
      (((V j).copies 0).kernel σ)).mean f ∂ν.val.toMeasure) = ((U j).law ν.val).mean f :=
    ((U j).law_mean ν.val f).symm
  simp_rw [he]
  unfold Law.mean
  have hl (x : P.menu.A × P.menu.A) (_ : x ∈ Finset.univ) :
      Integrable (fun X => ((K X).pair (H X)).mass x * f x) μ.toMeasure :=
    (h.pair_integrable x.1 x.2).mul_const _
  rw [integral_finsetSum _ hl]
  apply tendsto_finsetSum
  intro x _
  rw [integral_mul_const]
  exact (h.at_zero x.1 x.2).mul_const (f x)

theorem product_integrable (f g : P.menu.A → ℝ) :
    Integrable (fun X => (K X).mean f * (H X).mean g) μ.toMeasure := by
  simp_rw [← Law.pair_factor]
  exact integrable_finsetSum _ (fun x _ =>
    (h.pair_integrable x.1 x.2).mul_const (f x.1 * g x.2))

theorem product_limit (f g : P.menu.A → ℝ) :
    Tendsto (fun j => ∫ σ, (((W j).copies 0).kernel σ).mean f *
      (((V j).copies 0).kernel σ).mean g ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, (K X).mean f * (H X).mean g ∂μ.toMeasure)) := by
  simp_rw [← Law.pair_factor]
  exact h.pair_test _

omit h in
theorem square_eq {X : Type*} [MeasurableSpace X] {ρ : Measure X} {f g : X → ℝ}
    (h₁ : Integrable (fun x => f x * f x) ρ) (h₂ : Integrable (fun x => f x * g x) ρ)
    (h₃ : Integrable (fun x => g x * g x) ρ) :
    (∫ x, (f x - g x)^2 ∂ρ) =
      (∫ x, f x*f x ∂ρ) - 2 * (∫ x, f x*g x ∂ρ) + ∫ x, g x*g x ∂ρ := by
  rw [← integral_const_mul,← integral_sub h₁ (h₂.const_mul _),
    ← integral_add (h₁.sub' (h₂.const_mul _)) h₃]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem square_limit (hW : Paired s W W μ K K) (hV : Paired s V V μ H H) (f : P.menu.A → ℝ) :
    Tendsto (fun j => ∫ σ, ((((W j).copies 0).kernel σ).mean f -
      (((V j).copies 0).kernel σ).mean f)^2 ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, ((K X).mean f - (H X).mean f)^2 ∂μ.toMeasure)) := by
  rw [square_eq (hW.product_integrable f f) (h.product_integrable f f) (hV.product_integrable f f)]
  apply (((hW.product_limit f f).sub ((h.product_limit f f).const_mul 2)).add
    (hV.product_limit f f)).congr'
  filter_upwards with j
  symm
  have hi (U Z : Instrument P.menu.A) :
      Integrable (fun σ => (U.kernel σ).mean f * (Z.kernel σ).mean f) ν.val.toMeasure := by
    simp_rw [← Law.pair_factor]
    exact ((U.together Z).mean_local _).integrable ν.val
  exact square_eq (hi _ _) (hi _ _) (hi _ _)

end Paired

end UniqueCFT.Report.Lift
end
