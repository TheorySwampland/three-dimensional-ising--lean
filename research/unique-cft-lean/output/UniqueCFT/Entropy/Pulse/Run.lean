module

public import UniqueCFT.Entropy.Pulse.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a run of equal strokes the finite primitives coincide exactly
with the periodic trajectory used for compact containment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse PulseWord Set

variable {h τ a : ℝ}

theorem duration_run (h : ℝ) (m : ℕ) (i : Bool) :
    duration h (List.replicate m (.pulse i)) = m*h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, duration_cons, span_pulse, ih, Nat.cast_succ]
    ring

theorem trajectory_run (k : ℝ) (m : ℕ) (i : Bool) (hh : 0 < h)
    (hτ : 0 < τ) (hτ' : τ < 1 / 4) (ha : a ∈ Icc (0 : ℝ) (m*h)) :
    pathBend h τ k (List.replicate m (.pulse i)) a = bend h τ (strength k (.pulse i)) a ∧
    pathDrift h τ k (List.replicate m (.pulse i)) a = drift h τ (strength k (.pulse i)) a := by
  let v := strength k (.pulse i)
  induction m generalizing a with
  | zero =>
    have he : a = 0 := le_antisymm (by simpa using ha.2) ha.1
    subst a
    have hb := bend_end v 0 hh hτ hτ'
    have hc := drift_end v 0 hh hτ hτ'
    simpa [pathBend, pathDrift, v] using And.intro hb.symm hc.symm
  | succ m ih =>
    rw [List.replicate_succ', pathBend_append, pathDrift_append, duration_run]
    rcases le_total a (m*h) with hm | hm
    · obtain ⟨hb,hc⟩ := before k [.pulse i] hh hτ hτ'
        ((sub_nonpos.mpr hm).trans (mul_pos hτ hh).le)
      rw [hb,hc,add_zero,add_zero]
      exact ih ⟨ha.1,hm⟩
    let w := List.replicate m (Stroke.pulse i)
    have hw : duration h w = m*h := duration_run _ _ _
    have hm' : 0 ≤ (m:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have ht := ih (a := m*h) ⟨hm',le_rfl⟩
    have hd := trajectory_end k w hh hτ hτ'
    rw [hw] at hd
    have eb := hd.1.symm.trans (ht.1.trans (bend_end v m hh hτ hτ'))
    have ec := hd.2.symm.trans (ht.2.trans (drift_end v m hh hτ hτ'))
    obtain ⟨hb,hc⟩ := after k w hh hτ hτ' (a := a)
      (by rw [hw]; exact (sub_le_self _ (mul_pos hτ hh).le).trans hm)
    have hx : 0 ≤ a - m*h := sub_nonneg.mpr hm
    have hx' : a - m*h ≤ h := by
      have hu := ha.2
      rw [Nat.cast_succ] at hu
      linarith only [hu]
    have h₁ := bend_frame v m hh hτ hτ' hx hx'
    have h₂ := drift_frame v m hh hτ hτ' hx hx'
    simp only [Int.cast_natCast, add_sub_cancel] at h₁ h₂
    rw [eb] at hb
    rw [eb, ec, hw] at hc
    rw [hb, hc]
    simpa only [pathBend, pathDrift, add_zero, v] using And.intro h₁.symm h₂.symm

theorem trajectory_flats (h τ k : ℝ) (m : ℕ) :
    duration h (Path.flats m) = 4 * m * h ∧
      pathBend h τ k (Path.flats m) = 0 ∧ pathDrift h τ k (Path.flats m) = 0 := by
  refine ⟨by simp [duration,Path.endpoint_flats,Path.horizontal], ?_⟩
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    change pathBend h τ k (List.replicate (m+1) .flat) = 0 ∧
      pathDrift h τ k (List.replicate (m+1) .flat) = 0
    rw [List.replicate_succ]
    simp only [Path.flats] at ih
    simp only [pathBend, pathDrift, strength, zero_mul, ih.1, ih.2, Pi.zero_apply, zero_add,
      and_self]
    rfl

end UniqueCFT.Entropy.Pulse
end
