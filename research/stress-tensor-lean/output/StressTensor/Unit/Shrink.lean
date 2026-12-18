module

public import StressTensor.Unit.Main
public import StressTensor.Unit.Witness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform comparison with the fixed one-ring template, including
outer radii that shrink in physical units. Keep the rank-one error and
the change of coefficient separate until the last estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Measurement StressTensor.Mirror
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {K : MixedKernel}
    {P : Cell} {j : Channel} {l ω δ τ b : ℝ} {L : ℝ → ℝ × ℝ} {ℓ : ℝ × ℝ}

/-- A single coefficient chosen before the exterior radius. The first
estimate gives its comparison on every shell. The second controls the
same coefficient on the full doubling interval of cell scales. -/
theorem Cell.Size.uniform_residual (hp : P.Size ν l ω) (h : Regime l ω δ τ)
    (hm : P.MirrorFit ν j δ) :
    ∃ (c : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ S in atTop, ∀ t : ℝ, P.radius S ≤ t →
        ‖P.exterior ν S t - c S • forecast ν j.support t‖ ≤
          C * (P.radius S / t) ^ (3 + δ) * width l S ^ (-3 : ℝ)) ∧
      ExteriorEstimate (P.exterior ν) (forecast ν j.support) c τ := by
  obtain ⟨D, hd, hs⟩ := hp.support_bound
  obtain ⟨B, hb, hn⟩ := hp.norm_bound
  obtain ⟨m, α, hB, hgap, hf⟩ := hm.fit
  let k := powerFactor m α (3 + δ)
  have hk : 0 < k := powerFactor_pos hB hgap
  have hex : ∀ᶠ S in atTop, ∃ d : ℝ, ∀ t : ℝ, P.radius S ≤ t →
      ‖P.exterior ν S t - d • forecast ν j.support t‖ ≤
        k * (P.radius S / t) ^ (3 + δ) * ‖P.exterior ν S (P.radius S)‖ := by
    filter_upwards [hs, hf] with S hS hu
    obtain ⟨d, _, he⟩ := fixed_coefficient (P.exterior ν S) (forecast ν j.support)
      (zero_lt_one.trans_le hS.1) hB (add_pos (by norm_num) h.gap).le hgap hu.1
      (fun t ht => (hu.2 t ht).1)
      (fun _ _ ht ht' a => Q_difference ν (P.support S) j.support
        ((Cell.inside_box _).mono ht) (Cell.inside_one.mono (hS.1.trans ht)) ht' a)
      (fun _ ht => (hu.2 _ ht).2)
    exact ⟨d, he⟩
  obtain ⟨s, hh⟩ := eventually_atTop.1 hex
  let c (S : ℝ) := if hS : s ≤ S then (hh S hS).choose else 0
  have hc : ∀ᶠ S in atTop, ∀ t : ℝ, P.radius S ≤ t →
      ‖P.exterior ν S t - c S • forecast ν j.support t‖ ≤
        k * (P.radius S / t) ^ (3 + δ) * ‖P.exterior ν S (P.radius S)‖ := by
    filter_upwards [eventually_ge_atTop s] with S hS
    simpa only [c, dite_eq_left hS] using (hh S hS).choose_spec
  have hP : ∀ᶠ S in atTop, ‖P.exterior ν S (P.radius S)‖ ≤ B * width l S ^ (-3 : ℝ) :=
    hn.mono fun _ hS => (Q_norm_le _ _).trans hS
  refine ⟨c, k * B, mul_nonneg hk.le hb, ?_, exterior_estimate h hd hb hk.le
    (hs.mono fun _ hS => ⟨zero_lt_one.trans_le hS.1, hS.2⟩) hP hc⟩
  filter_upwards [hc, hP, hs] with S hc' hP' hS t ht
  have hr := zero_lt_one.trans_le hS.1
  have ht' := hr.trans_le ht
  exact (hc' t ht).trans ((mul_le_mul_of_nonneg_left hP' (by positivity :
    0 ≤ k * (P.radius S / t) ^ (3 + δ))).trans_eq (by ring))

/-- Extend an eventual upper bound to every t ≥ 1 using contractivity
on the bounded part. -/
theorem Channel.all_radii (j : Channel)
    (hb : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν j.support t‖ ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ‖forecast ν j.support t‖ ≤ B * t ^ (-3 : ℝ) := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp hb
  let B := |s| ^ 3 * ‖reading ν j.support‖ + |b|
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hB, fun t ht => ?_⟩
  have hp := zero_lt_one.trans_le ht
  rw [Real.rpow_neg hp.le, Real.rpow_ofNat, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  rcases le_total s t with h | h
  · exact (hs t h).trans ((le_abs_self b).trans (le_add_of_nonneg_left (by positivity)))
  exact (mul_le_mul (pow_le_pow_left₀ hp.le (h.trans (le_abs_self s)) 3) (Q_norm_le _ _)
    (norm_nonneg _) (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg b))

def Shrinking (ν : CriticalState) (P : Cell) (j : Channel) (ℓ l δ τ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S in atTop, ∀ t : ℝ, P.radius S ≤ t →
    ‖P.exterior ν S t - (-1 / ℓ) • forecast ν j.support t‖ ≤
      C * ((P.radius S / t) ^ (3 + δ) * width l S ^ (-3 : ℝ) +
        S ^ (-τ) * t ^ (-3 : ℝ))

/-- Fixed-coefficient estimate at all radii down to the cell support.
The unit is specified by its original full-radius limit. -/
theorem Cell.Size.shrinking_of_witness (hp : P.Size ν l ω) (h : Regime l ω δ τ)
    (hm : P.MirrorFit ν j δ)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (w : P.Witness ν z L j τ)
    (hL : Tendsto L atTop (𝓝 ℓ))
    (hb : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν j.support t‖ ≤ b) :
    Shrinking ν P j (j.amount ℓ) l δ τ := by
  obtain ⟨c, C, hC, hc, he⟩ := hp.uniform_residual h hm
  obtain ⟨M, hM, hchange⟩ := w.change
  have hs : ∀ᶠ S : ℝ in atTop, Inside (1 / 8 * S) (box ⌊P.radius S⌋₊) :=
    (hp.sublinear h (by norm_num : (0 : ℝ) < 1 / 8)).mono fun _ ht => (Cell.inside_box _).mono ht
  obtain ⟨_, hcomp⟩ := comparison_of_exterior hl w.inner w.family w.outer
    P.support j.support hs Cell.inside_one he hM hchange
  obtain ⟨a, ha⟩ := hcomp.signed_of_probe h.power w.nonzero w.limit w.raw
  have ht : Tendsto (fun R => j.amount (L R)) atTop (𝓝 (j.amount ℓ)) := by
    cases j
    · exact hL.fst_nhds
    · exact hL.snd_nhds
  obtain rfl := tendsto_nhds_unique ha.scale ht
  obtain ⟨D, hD, hd⟩ := ha.rate
  obtain ⟨B, hB, he'⟩ := j.all_radii hb
  obtain ⟨_, _, hr⟩ := hp.support_bound
  let N := max C (D * B)
  refine ⟨N, hC.trans (le_max_left _ _), ?_⟩
  filter_upwards [hc, hd, hr, eventually_gt_atTop 0] with S hs' hd' hr' hS t hrt
  have hp' := zero_lt_one.trans_le hr'.1
  have ht' := hp'.trans_le hrt
  have hg := width_pos l S
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c S • forecast ν j.support t) _).trans
    (add_le_add ?_ ?_)
  · exact (hs' t hrt).trans ((mul_assoc _ _ _).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul hd' (he' t (hr'.1.trans hrt)) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm D _ B]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem Cell.Size.shrinking (hp : P.Size ν l ω) (h : Regime l ω δ τ)
    (hm : P.MirrorFit ν j δ)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (_hu : ∀ᶠ R in atTop, 0 < j.amount (L R))
    (hx : MovingScaleLimit ν z L K)
    (hw : ∃ w : PolarizedWindow K j.polarization, P.Response ν z w τ)
    (hL : Tendsto L atTop (𝓝 ℓ))
    (hb : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν j.support t‖ ≤ b) :
    Shrinking ν P j (j.amount ℓ) l δ τ := by
  obtain ⟨_, hw⟩ := hw
  exact hp.shrinking_of_witness h hm hl (hw.witness hx) hL hb

end StressTensor.Unit
end
