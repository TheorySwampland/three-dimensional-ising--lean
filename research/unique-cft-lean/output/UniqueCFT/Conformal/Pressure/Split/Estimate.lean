module

public import UniqueCFT.Conformal.Pressure.Split.Integral
public import UniqueCFT.Conformal.Pressure.Average.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A priori estimates for a square whose opposite vertices are
regular. The intermediate vertex is measured by its maximal displacement
up to the current time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : TubeAxis H} {U : Flow (Motion H)} {Ω v : H}
namespace Square

variable (p : Square M v) (h : HST M Ω U A)

include h

theorem sample_bound {s r C d : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hc : 0 ≤ C) (hd : 0 ≤ d)
    (hv : ∀ t ∈ Icc 0 s, ‖U t v - v‖ ≤ Real.sqrt s)
    (hw : ∀ t ∈ Icc 0 s, ‖U t p.w - p.w‖ ≤ Real.sqrt s)
    (hb : ∀ t ∈ Icc 0 s, ‖U t p.b - p.b‖ ≤ d)
    (he : rightEnergy U s v + rightEnergy U s p.w + 2 ≤ C) :
    s * rightEnergy U s p.b ≤ (C * Real.sqrt r + 4*d) * Real.sqrt s := by
  have hi := p.short_bound h hs zero_le_one hd (by simpa only [one_mul] using hv)
    (by simpa only [one_mul] using hw) hb
  rw [one_pow, mul_one, mul_one] at hi
  have hn := rightEnergy_nonneg h.positive hs p.a
  have hp := Real.sqrt_pos.mpr hs
  have h₁ : Real.sqrt s * rightEnergy U s p.b ≤ C * Real.sqrt s + 4 * d := by
    have h₂ : rightEnergy U s p.b ≤ C + 4 * d / Real.sqrt s := by linarith only [hi,hn,he]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hp.le
    rwa [add_mul, div_mul_cancel₀ _ hp.ne', mul_comm (rightEnergy _ _ _)] at h₃
  calc
    _ = (Real.sqrt s * rightEnergy U s p.b) * Real.sqrt s := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt hs.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h₁.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsr) hc) _)) hp.le

omit h in
private theorem estimate_displacement {C d r : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (hh : d ≤ 17 * Real.sqrt (2 * (C * Real.sqrt r + 4*d)) * Real.sqrt (Real.sqrt r)) :
    d ≤ Real.sqrt (1156 * C + 2312 ^ 2) * Real.sqrt r := by
  apply (sq_le_sq₀ hd (by positivity)).mp
  have hs := pow_le_pow_left₀ hd hh 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hs
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr.le]
  nlinarith only [hs, sq_nonneg (d - 2312 * Real.sqrt r),
    congrArg (fun s => 578 * C * s) (Real.sq_sqrt hr.le),
    congrArg (fun s => 2312 ^ 2 * s) (Real.sq_sqrt hr.le)]

/-- Closing an estimate which has one intermediate displacement on
the right. Its square is bounded by a constant times the interval length. -/
theorem close_bound {r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (hv : ∀ t ∈ Icc 0 r, ‖U t v - v‖ ≤ Real.sqrt t)
    (hw : ∀ t ∈ Icc 0 r, ‖U t p.w - p.w‖ ≤ Real.sqrt t)
    (he : ∀ s ∈ Ioc 0 r, rightEnergy U s v + rightEnergy U s p.w + 2 ≤ C)
    (h₀ : ∀ L : ℝ, 0 ≤ L →
      (∀ s ∈ Ioc 0 r, s * rightEnergy U s p.b ≤ L * Real.sqrt s) →
      ∀ t ∈ Icc 0 r, ‖U t p.b - p.b‖ ≤ 17 * Real.sqrt (2*L) * Real.sqrt (Real.sqrt r)) :
    ∀ t ∈ Icc 0 r, ‖U t p.b - p.b‖ ≤ Real.sqrt (1156 * C + 2312 ^ 2) * Real.sqrt r := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (show (Icc 0 r).Nonempty from ⟨0, le_rfl, hr.le⟩)
    (((h.continuous p.b).sub (continuous_const (y := p.b))).norm.continuousOn (s := Icc 0 r))
  let d := ‖U u p.b - p.b‖
  have hd : 0 ≤ d := norm_nonneg _
  have hj (s : ℝ) (hs : s ∈ Ioc 0 r) :
      s * rightEnergy U s p.b ≤ (C * Real.sqrt r + 4*d) * Real.sqrt s := by
    refine p.sample_bound h hs.1 hs.2 hc hd ?_ ?_ ?_ (he s hs)
    · exact fun t ht => (hv t ⟨ht.1,ht.2.trans hs.2⟩).trans (Real.sqrt_le_sqrt ht.2)
    · exact fun t ht => (hw t ⟨ht.1,ht.2.trans hs.2⟩).trans (Real.sqrt_le_sqrt ht.2)
    · exact fun _ ht => hm ⟨ht.1,ht.2.trans hs.2⟩
  have ht := estimate_displacement hr hc hd (h₀ _ (by positivity) hj u hu)
  exact fun _ h' => (hm h').trans ht

end Square
end UniqueCFT.Entropy.Pressure
end

