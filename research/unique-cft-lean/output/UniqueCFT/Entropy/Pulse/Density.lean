module

public import UniqueCFT.Entropy.Pulse.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local density from one finite increment

The shift interval, the common height on the translated supports
and the single finite charge determine the constant. No derivative
of an infinite-volume quantity appears in the proof.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra MeasureTheory Filter Set
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {U : Profile → VonNeumannAlgebra H} {X Y : VonNeumannAlgebra H}
    {b B f : Profile} {δ s : ℝ} {m : ℕ}

theorem spread_le_scale {t : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hB : Direction B) (ht : 0 ≤ t)
    (h : ∀ x u, u ∈ Icc 0 δ → f (x+u) ≠ 0 → s ≤ B x)
    (he : ∀ x, spread f δ m x ≤ t) : spread f δ m ≤ (t/s) • B := by
  intro x
  change spread f δ m x ≤ (t/s) * B x
  by_cases hx : s ≤ B x
  · exact (he x).trans ((div_mul_cancel₀ t hs.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hx (div_nonneg ht hs.le)))
  have hz : spread f δ m x = 0 := by
    simp only [spread, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translateProfile]
    apply Finset.sum_eq_zero
    intro j hj
    rw [not_ne_iff.mp (fun hn => hx (h _ _ (gridTranslate_mem hδ hj) hn)), mul_zero]
  rw [hz]
  exact mul_nonneg (div_nonneg ht hs.le) (hB.nonneg x)

namespace ShiftWindow

variable (w : ShiftWindow Ω U X Y b B δ) (c : IncreasingCost Ω U) (v : Vacuum Ω)

include w c v in
theorem density (hf : Direction f) (hc : HasCompactSupport f) (hb : f ≤ b)
    (hs : 0 < s) (h : ∀ x u, u ∈ Icc 0 δ → f (x+u) ≠ 0 → s ≤ B x)
    (hd : stepCost Ω U Y B B ≠ ⊤) :
    chargeAt Ω (U 0) (U f) X ≤
      ENNReal.ofReal (2 * (stepCost Ω U Y B B).toReal / (δ*s) * ∫ t, f t) := by
  let D := (stepCost Ω U Y B B).toReal
  let I := ∫ t, f t
  have hi : 0 ≤ I := integral_nonneg fun x => hf.nonneg x
  have hδ := w.width
  have hfin := ne_top_of_le_ne_top hd ((w.average c v hf hb one_pos).trans
    (c.monotone v w.large (w.spread_le hb one_pos) w.apart))
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  let g := fun ε : ℝ => 2 * ((I/δ+ε)/s) * D
  have hg : Continuous g := by unfold g; fun_prop
  have he : 2 * D / (δ*s) * I = g 0 := by
    unfold g
    rw [add_zero]
    ring
  refine le_trans ?_ he.symm.le
  have hl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := hg.continuousWithinAt
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he' : 0 < ε := hε
  have ht := add_pos_of_nonneg_of_pos (div_nonneg hi hδ.le) he'
  obtain ⟨m,hm,hx⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (spread_le_integral hf hc hδ he')).exists
  have hl' := w.spread_le hb hm
  have hf' := ne_top_of_le_ne_top hd (c.monotone v w.large hl' w.apart)
  exact (ENNReal.toReal_mono hf' (w.average c v hf hb hm)).trans
    (c.amplitude v w.large (direction hf m) hl' (div_pos ht hs)
      (spread_le_scale hδ hs w.large ht.le h hx) w.apart w.test hd)

end ShiftWindow
end UniqueCFT.Entropy.Pressure
end
