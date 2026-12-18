module

public import StressTensor.Unit.PowerCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The large power cutoff at the lifted radius need never fit below
the observation radius t. Only its coefficient is transferred to the
smaller cutoff M, by comparing the two finite readings at each step. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (fixed fixed_local profile)
open StressTensor.Affine.Locality (Tail)
open StressTensor.Mirror (Scalar forecast reading reading_ae)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {L : ℝ → ℝ × ℝ} {K : MixedKernel} {ℓ : ℝ × ℝ}
    {j : Channel} {l ω δ τ u : ℝ} {F : Tensor → Cell} {N : ℕ} {A : Tensor}

theorem norm_cutoff (h : Regime l ω δ τ) (hp : (profile ν l ω A).Size ν l ω)
    (ht : Tail ν A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ M : ℝ, 4 ≤ M → M ≤ liftCutoff l ω s →
      ‖reading ν (fixed_local ν s M A)‖ ≤ B * (s:ℝ) ^ (-3:ℝ) := by
  obtain ⟨B,hb,he⟩ := hp.norm_bound
  obtain ⟨C,hc,hf⟩ := ht 0
  refine ⟨B+C, add_nonneg hb hc, ?_⟩
  filter_upwards [(lift_tendsto h.width_lt_one).eventually he, hf] with s hs hg ho M hm hy
  let y := liftCutoff l ω s
  change ‖reading ν (fixed_local ν (Affine.side l (liftRadius l s)) y A)‖ ≤
    B * (width l (liftRadius l s)) ^ (-3:ℝ) at hs
  rw [lift_side h.width_lt_one ho, lift_width h.width_lt_one ho] at hs
  have hd : ‖reading ν (fixed_local ν s y A) - reading ν (fixed_local ν s M A)‖ ≤
      (s:ℝ) ^ (-3:ℝ) * C := by
    have hx : reading ν (fixed_local ν s y A) - reading ν (fixed_local ν s M A) =
        reading ν (diff_local ν s M y A) := by
      apply Lp.ext
      filter_upwards [reading_ae ν (fixed_local ν s y A), reading_ae ν (fixed_local ν s M A),
        reading_ae ν (diff_local ν s M y A), Lp.coeFn_sub (reading ν (fixed_local ν s y A))
          (reading ν (fixed_local ν s M A))] with σ hf' hg' hu hv
      rw [hv, Pi.sub_apply, hf', hg', hu, Pi.sub_apply]
    rw [hx]
    simpa only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] using
      diff_norm (hg ho M y hm hy)
  have heq := norm_sub_le (reading ν (fixed_local ν s y A))
    (reading ν (fixed_local ν s y A) - reading ν (fixed_local ν s M A))
  rw [sub_sub_cancel] at heq
  rw [add_mul, mul_comm C]
  exact heq.trans (add_le_add hs hd)

theorem coefficient_cutoff (hcal : CalibratedSigned ν z L K F u ℓ)
    (q : Scalar ν j δ) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (h : Regime l ω δ τ) (hp : (profile ν l ω j.polarization).Size ν l ω)
    (w : (profile ν l ω j.polarization).Witness ν z L j τ)
    (ht : Tail ν j.polarization) (hN : 3 < N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ M : ℝ, 4 ≤ M → M ≤ liftCutoff l ω s →
      |q.coeff (fixed ν s M j.polarization) - -1 / j.amount ℓ| ≤
        D * (M ^ (3 - (N:ℝ)) + (s:ℝ) ^ (-τ)) := by
  obtain ⟨B,hb,he⟩ := coefficient_reference hcal q hl h hp w
  obtain ⟨C,hc,hf⟩ := coefficient_tail q ht hN
  refine ⟨max C B, hc.trans (le_max_left _ _), ?_⟩
  filter_upwards [he,hf] with s ha hd ho M hm hy
  have hp' : 0 < M := by linarith only [hm]
  refine (abs_sub_le _ (q.coeff (fixed ν s (liftCutoff l ω s) j.polarization)) _).trans ?_
  rw [abs_sub_comm _ (q.coeff _), mul_add]
  exact add_le_add ((hd ho M _ hm hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((ha ho).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

def SideEstimate (ν : CriticalState) (ℓ : ℝ × ℝ) (j : Channel) (l ω δ τ : ℝ) (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ M : ℝ, 4 ≤ M → M ≤ liftCutoff l ω s →
    ∀ t : ℝ, (s:ℝ)*M ≤ t →
    ‖forecast ν (fixed_local ν s M j.polarization) t -
      (-1 / j.amount ℓ) • forecast ν j.support t‖ ≤
      C * ((((s:ℝ)*M)/t) ^ (3+δ) * (s:ℝ) ^ (-3:ℝ) +
        (M ^ (3 - (N:ℝ)) + (s:ℝ) ^ (-τ)) * t ^ (-3:ℝ))

theorem side_estimate (hcal : CalibratedSigned ν z L K F u ℓ)
    (j : Channel) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (h : Regime l ω δ τ) (hp : (profile ν l ω j.polarization).Size ν l ω)
    (w : (profile ν l ω j.polarization).Witness ν z L j τ)
    (q : Scalar ν j δ) (ht : Tail ν j.polarization) (hN : 3 < N) :
    SideEstimate ν ℓ j l ω δ τ N := by
  obtain ⟨B,hb,he⟩ := norm_cutoff h hp ht
  obtain ⟨C,hc,hq⟩ := q.bound
  obtain ⟨r,hr⟩ := eventually_atTop.mp hq
  obtain ⟨D,hd,hf⟩ := coefficient_cutoff hcal q hl h hp w ht hN
  obtain ⟨_,hg⟩ := j.unscale_ne (hcal.amount_ne j) hcal.prediction
  obtain ⟨K,hk,hK⟩ := j.all_radii hg
  let U := max (C*B) (D*K)
  refine ⟨U, (mul_nonneg hc hb).trans (le_max_left _ _), ?_⟩
  filter_upwards [he, hf, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hs hu hsr ho M hm hy t hmt
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from ho.pos)
  have hm' : 1 ≤ M := by linarith only [hm]
  have hst := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) s) hm'
  have ht' := (hs'.trans hst).trans hmt
  have htp := zero_lt_one.trans_le ht'
  have hch := Affine.fixed_character ν ho M j
  rw [← profile_frame] at hch
  have ha := (hr _ (hsr.trans hst) _ _ (fixed_local ν s M j.polarization)
    hch (Cell.inside_box _)).2 t hmt
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (q.coeff (fixed ν s M j.polarization) • forecast ν j.support t) _).trans (add_le_add ?_ ?_)
  · refine ha.trans ((mul_le_mul_of_nonneg_left (hs ho M hm hy) (by positivity)).trans ?_)
    rw [mul_mul_mul_comm C _ B]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (hu ho M hm hy) (hK t ht') (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm D _ K]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end StressTensor.Unit
end
