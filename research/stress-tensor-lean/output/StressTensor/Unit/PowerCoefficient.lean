module

public import StressTensor.Unit.Tail
public import StressTensor.Unit.ShrinkingSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Identify the fixed coefficient of the linear exterior projection
using the physical probe. At each odd side the reference cutoff is the
one obtained from the power-width argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (fixed profile)
open StressTensor.Mirror (Scalar forecast reading Inside)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {L : ℝ → ℝ × ℝ} {K : MixedKernel} {ℓ : ℝ × ℝ}
    {j : Channel} {l ω δ τ u : ℝ} {F : Tensor → Cell}

theorem scalar_exterior (q : Scalar ν j δ) (h : Regime l ω δ τ)
    (hp : (profile ν l ω j.polarization).Size ν l ω) :
    ExteriorEstimate ((profile ν l ω j.polarization).exterior ν) (forecast ν j.support)
      (fun S => q.coeff ((profile ν l ω j.polarization).value S)) τ := by
  let P := profile ν l ω j.polarization
  obtain ⟨C,hC,hq⟩ := q.bound
  obtain ⟨B,hB,hb⟩ := hp.norm_bound
  obtain ⟨D,hD,hd⟩ := hp.support_bound
  refine exterior_of_value (r := P.radius) (v := fun S => reading ν (P.support S))
    h hD hB hC (hd.mono fun _ hr => ⟨zero_lt_one.trans_le hr.1,hr.2⟩) hb ?_
  filter_upwards [(profile_radius (ν := ν) h j.polarization).eventually hq] with S hs
  exact (hs _ _ (P.support S) (profile_character j S) (Cell.inside_box _)).2

theorem scalar_fixed (q : Scalar ν j δ) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (h : Regime l ω δ τ) (hp : (profile ν l ω j.polarization).Size ν l ω)
    (w : (profile ν l ω j.polarization).Witness ν z L j τ) :
    ∃ a, FixedSigned (fun S => q.coeff ((profile ν l ω j.polarization).value S))
      (fun R => j.amount (L R)) τ a := by
  let P := profile ν l ω j.polarization
  have he := scalar_exterior q h hp
  obtain ⟨M,hM,hm⟩ := w.change
  have hs : ∀ᶠ S : ℝ in atTop, Inside (1 / 8 * S) (box ⌊P.radius S⌋₊) :=
    (hp.sublinear h (by norm_num : (0 : ℝ) < 1 / 8)).mono fun _ ht => (Cell.inside_box _).mono ht
  obtain ⟨_,hc⟩ := comparison_of_exterior hl w.inner w.family w.outer
    P.support j.support hs Cell.inside_one he hM hm
  exact hc.signed_of_probe h.power w.nonzero w.limit w.raw

/-- Read the coefficient at the reference cutoff on every large odd
side. Its power error is independent of the coarse physical width. -/
theorem coefficient_reference (hcal : CalibratedSigned ν z L K F u ℓ)
    (q : Scalar ν j δ) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (h : Regime l ω δ τ) (hp : (profile ν l ω j.polarization).Size ν l ω)
    (w : (profile ν l ω j.polarization).Witness ν z L j τ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, Odd s →
      |q.coeff (fixed ν s (liftCutoff l ω s) j.polarization) - -1 / j.amount ℓ| ≤
        B * (s:ℝ) ^ (-τ) := by
  obtain ⟨a, ha⟩ := scalar_fixed q hl h hp w
  have ht : Tendsto (fun R => j.amount (L R)) atTop (𝓝 (j.amount ℓ)) := by
    cases j
    · exact hcal.scale.fst_nhds
    exact hcal.scale.snd_nhds
  obtain rfl := tendsto_nhds_unique ha.scale ht
  obtain ⟨B,hb,he⟩ := ha.rate
  refine ⟨B,hb,?_⟩
  filter_upwards [(lift_tendsto h.width_lt_one).eventually he] with s hs ho
  change |q.coeff (fixed ν (Affine.side l (liftRadius l s)) (liftCutoff l ω s)
    j.polarization) - -1 / j.amount ℓ| ≤ _ at hs
  rw [lift_side h.width_lt_one ho] at hs
  have hs' : 0 < (s:ℝ) := by exact_mod_cast ho.pos
  exact hs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    hs' (lift_large h ho.pos) (neg_nonpos.mpr h.power.le)) hb)

end StressTensor.Unit
end
