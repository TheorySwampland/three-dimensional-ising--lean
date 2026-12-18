module

public import StressTensor.Affine.Collision.Triple
public import StressTensor.Affine.Norm.Spread.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! All collision channels on a spread full lattice. The dyadic cutoff
may be chosen after the mesh, so no repeated lattice tuple is lost. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision MeasureTheory

variable {D : Finset Site} {ν : CriticalState} {s : ℕ} {g : Geometry} {o : Site}
    {b v : Site → ℝ} {Q H L : ℝ} {X Y : Type*}

/-- The transport velocity that goes with `s / 4` in the channel data. -/
def speed (s : ℕ) (p : X → Site) (v : Site → ℝ) (x : X) := 2 * v (p x) / s

namespace Layout

variable [PseudoMetricSpace X] [MeasurableSpace Y] {p : X → Site}
    {U : Y → Space D} {w : Y → State D → ℝ}

theorem channels (u : Tool ν) (q : Calibration ν g.s.γ L)
    (h : Layout u.b L g s p) (hin : ∀ x, p x ∈ D)
    (hw : Reweight ν D b s g.s.l o U w)
    (hv : ∀ i, g.s.l * s / 2 ≤ (latticeRadius (i - o) : ℝ) → v i = 0)
    (j : Fin 3) (N : ℕ) :
    (signalData ν D s p j).Channels g (weights ν D b s g.s.l o U w) (speed s p v)
      (u.costConstant q) N := by
  have hcenter (x : X) (hx : speed s p v x ≠ 0) :
      (latticeRadius (p x - o) : ℝ) ≤ g.s.l * s / 2 := by
    by_contra! he
    exact hx (by simp only [speed, hv _ he.le, mul_zero, zero_div])
  refine ⟨(u.costConstant_pos q).le, ?_, ?_, ?_, ?_⟩
  · intro x hx a ha
    obtain ⟨t, hc, ht, hsmall⟩ := h.single (hcenter x hx) ha
    exact u.single_signal q j hw hin hc ht hsmall
  · intro x y _ d hd _
    exact u.reference_signal q j (h.inner hd) (h.fit d)
  · intro x y hx d a ha hd _ hs
    obtain ⟨t, r, m, hc, hp, ht, hm, htr, hr⟩ := h.pair (hcenter x hx) hd ha hs
    exact u.pair_signal q j hw hin hc hp ht hm htr hr
  intro y hy d k f hf hd hk hs hj hfar
  have hc := h.clear (hcenter _ hy) hf.pos (level_le hf) (gap := f / 2) (by linarith [hf.pos])
  have hT := h.plan.fits_self hf.pos h.size ((level_le hf).trans g.s.small)
  have ht := h.triple hd hk hj hfar
  by_cases hi : g.isolated y 0 1
  · have hw₁ := (hi.2.2 (2 : Fin 3) (by decide) (by decide)).2.le.trans hk.2
    have hs₁ : g.A * g.s.width d ≤ 2 * g.s.width k := by
      linarith [mul_le_mul_of_nonneg_left hd.1.le g.A_pos.le]
    obtain ⟨r, R, hp, htr, hr, hmR, hR⟩ := ht.centered h.plan
      (by linarith [mul_le_mul_of_nonneg_right hs₁ h.pos.le])
    exact u.centered_signal q j hw hin hi hc hp (h.fit d) (h.fit k) hT htr hr hmR hR
  have hh := obstruction hi hs hd hk
  obtain ⟨R, hp, htR, hR⟩ := ht.raw h.plan
    (by linarith [mul_le_mul_of_nonneg_right hh h.pos.le])
  exact u.raw_signal q j hw hin hi hc hp (h.fit d) (h.min_fit hd hk hi hs) hT htR hR

end Layout

namespace GridData

variable (m : Spread.Data ν D b s o g.s.l Q)

include m in
theorem layout {k : ℕ} (h : Plan k g.A L) (hs : 1 ≤ (s : ℝ)) :
    Layout k L g s (Spread.site D s) :=
  ⟨h, hs, m.lower, m.upper⟩

include m in
theorem velocity (hs : 1 ≤ (s : ℝ)) (hH : 0 < H) (hv : ∀ i, |v i| ≤ H * s)
    (hl : ∀ i j, |v i - v j| ≤ H * latticeRadius (i - j)) :
    Velocity (speed s (Spread.site D s) v) (4 * H) := by
  have hs' := zero_lt_one.trans_le hs
  refine ⟨by positivity, fun x => ?_, fun x y => ?_⟩
  · rw [speed, abs_div, abs_of_pos hs', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      div_le_iff₀ hs']
    linarith [hv (Spread.site D s x), mul_pos hH hs']
  rw [speed, speed, ← sub_div, ← mul_sub, abs_div, abs_of_pos hs', abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hs']
  have h := m.precise y x
  rw [dist_comm] at h
  linarith [hl (Spread.site D s x) (Spread.site D s y), mul_le_mul_of_nonneg_left h hH.le]

include m in
theorem volume (hQ : 1 ≤ Q) : VolumeBound g.s m.μ Q := ⟨hQ, m.total, m.ball⟩

end GridData
end StressTensor.Affine.Collision
end
