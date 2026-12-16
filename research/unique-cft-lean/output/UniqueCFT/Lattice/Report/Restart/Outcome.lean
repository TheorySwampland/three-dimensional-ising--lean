module

public import UniqueCFT.Lattice.Report.Restart.Budget
public import UniqueCFT.Lattice.Report.Restart.Letter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All cell readings with controlled secants forget the input,
uniformly over the physical instruments and the bounded interval
of relative gains. The comparison takes place on the true spin law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory QFTModel.Ising3D Response Response.Block Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D ε α C : ℝ} {W V : Allowed P s}
    {F : TemperedField → ℝ} {S : Finset RealTest}

def trial (W : Allowed P s) (n : ℕ) (α : ℝ) (F : TemperedField → ℝ) (σ : SpinConfiguration) :=
  (Law.array (laws W n σ)).mean
    (fun x => F (tableField n (α * W.referenceGain n) P.menu.mark x))

theorem Curve.pointwise (hf : Curve F S C) (W V : Allowed P s) (n : ℕ) (α : ℝ)
    (σ : SpinConfiguration) :
    (trial W n α F σ - trial V n α F σ)^2 ≤
      2 * (C^2*S.card * ∑ f ∈ S, shiftBudget W V n α f σ +
        exchangeBudget W V n α C S σ) := by
  let r := (α*V.referenceGain n)/(n:ℝ)^3
  let U := center (laws W n σ) P.menu.mark (atoms n r) F (massField (laws V n σ) P.menu.mark r)
  have h₁ : (trial W n α F σ - U)^2 ≤ C^2*S.card * ∑ f ∈ S, shiftBudget W V n α f σ := by
    have h := hf.bridge_error (laws W n σ) (laws V n σ) P.menu.mark P.menu.unit
      (α * W.referenceGain n) r
    apply h.trans_eq
    simp only [r,shiftBudget,signal,factor,div_eq_mul_inv,mul_assoc]
  have h₂ : (U - trial V n α F σ)^2 ≤ exchangeBudget W V n α C S σ := by
    have h := hf.bridge_exchange (laws W n σ) (laws V n σ) P.menu.mark P.menu.unit
      (α * V.referenceGain n)
    apply h.trans_eq
    simp only [exchangeBudget,gap,factor,div_eq_mul_inv,mul_assoc]
  exact le_trans (b := 2 * ((trial W n α F σ - U)^2 + (U - trial V n α F σ)^2))
    (by linarith only [sq_nonneg (trial W n α F σ - 2*U + trial V n α F σ)])
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le_two)

theorem Curve.integrated (hf : Curve F S C) (W V : Allowed P s) (n : ℕ) (α : ℝ)
    (h₁ : ∀ f ∈ S, (∫ σ, shiftBudget W V n α f σ ∂ν.val.toMeasure) ≤ ε * D^2)
    (h₂ : (∫ σ, exchangeBudget W V n α C S σ ∂ν.val.toMeasure) ≤ ε * D^2) :
    (∫ σ, (trial W n α F σ - trial V n α F σ)^2 ∂ν.val.toMeasure) ≤
      (2 * (C^2*(S.card : ℝ)^2 + 1)) * ε * D^2 := by
  have hs := integrable_finsetSum S (fun f _ => shift_integrable W V n α f)
  have hh := hs.const_mul (C^2*S.card)
  have hx := exchange_integrable W V n α C S
  apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hh.add hx).const_mul 2) (.of_forall (hf.pointwise W V n α))).trans
  rw [integral_const_mul,integral_add' hh hx,integral_const_mul,
    integral_finsetSum S (fun f _ => shift_integrable W V n α f)]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h₁)
      (by positivity : 0 ≤ C^2*S.card)) h₂) zero_le_two).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

theorem Curve.eventually_trial (hf : Curve F S C) (P : Protocol ν p) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {D α : ℝ},
      Close W V D → 0 < D → |α| ≤ 2 →
      (∫ σ, (trial W n α F σ - trial V n α F σ)^2 ∂ν.val.toMeasure) ≤ ε * D^2 := by
  let B := 2 * (C^2*(S.card : ℝ)^2 + 1)
  have hB : 0 < B := by unfold B; positivity
  have hd := div_pos he hB
  filter_upwards [(eventually_all_finset S).mpr (fun f _ => eventually_shift P f hd),
    eventually_exchange P S hf.nonneg hd] with n hs hx
  intro s W V D α hD hpos hα
  apply (hf.integrated W V n α (fun f h => hs f h hD hpos hα) (hx hD hα)).trans_eq
  change B*(ε/B)*D^2 = _
  rw [mul_div_cancel₀ _ hB.ne']

theorem trial_letter (W : Allowed P s) (n : ℕ) (α : ℝ) (i : P.menu.I)
    (b : P.menu.A) (σ : SpinConfiguration) :
    trial W n α (fun X => ((P.menu.rule i).sensor.read X).mass b) σ =
      (W.output n i (α * W.referenceGain n) σ).mass b := by
  unfold trial
  change (Law.array (laws W n σ)).mean _ =
    (Law.array (laws W n σ)).mean (fun x =>
      ((P.menu.rule i).block n (α * W.referenceGain n) P.menu.mark x).mass b)
  apply congrArg (Law.array (laws W n σ)).mean
  funext x
  simp only [Formula.sensor,Sensor.windows,Formula.block,tableField_apply]

theorem Tame.output_square (h : Tame P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : P.menu.I) (b : P.menu.A)
      {s : ℕ} {W V : Allowed P s} {D α : ℝ},
      Close W V D → 0 < D → |α| ≤ 2 →
      (∫ σ, ((W.output n i (α * W.referenceGain n) σ).mass b -
        (V.output n i (α * V.referenceGain n) σ).mass b)^2 ∂ν.val.toMeasure) ≤ ε * D^2 := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  obtain ⟨S,C,hc⟩ := h i b
  filter_upwards [hc.eventually_trial P he] with n hu
  intro s W V D α hD hd ha
  simp_rw [← trial_letter]
  exact hu hD hd ha

end UniqueCFT.Report.Restart
end
