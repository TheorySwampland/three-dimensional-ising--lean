module

public import UniqueCFT.Selection.PotentialBudget
public import UniqueCFT.Selection.PotentialCoarse
import Mathlib.Tactic.Linarith

/-! Shared input for the fixed-table upper estimate and for changing
radius tests near a quiet endpoint. Z accounts for angular work. S
controls the error in a single log-radius derivative. Only S must be
comparable under unit time shifts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- A common derivative bound pays for both nonnegative terms. The error
in each individual radius derivative is e + w (1 + S). -/
structure SliceEnergy (P : AngularProfile) (T : ℕ → ℕ)
    (Z S : ℕ → ℝ → ℝ) (e w : ℕ → ℝ) (A B : ℝ) : Prop where
  intercept : 0 ≤ A
  slope : 0 ≤ B
  weight : ∀ᶠ i in atTop, 0 ≤ w i
  base_small : Tendsto e atTop (𝓝 0)
  weight_small : Tendsto w atTop (𝓝 0)
  budget : ∀ᶠ i in atTop, ∀ u : ℝ, (T i : ℝ) ≤ u →
    0 ≤ Z i u ∧ 0 ≤ S i u ∧ Z i u + S i u ≤ A + B * deriv (P.table i) u
  slices : ∀ᶠ i in atTop, ∀ u : ℝ, (T i : ℝ) ≤ u → ∃ G J : ℝ × ℝ → ℝ,
    SquareSlope (radiusAverage P.α (P.raw i) u) G J P.a P.b (e i + w i * (1 + S i u))

variable {P : AngularProfile} {T : ℕ → ℕ} {Z S : ℕ → ℝ → ℝ} {e w : ℕ → ℝ}
  {A B C D : ℝ} {V : ℝ → ℝ}

/-- At quiet centers, a unit shift of S costs a bounded factor.
Consequently there is a vanishing uniform radius error on each window. -/
theorem SliceEnergy.quiet (h : SliceEnergy P T Z S e w A B)
    (hC : 0 ≤ C) (hshift : ∀ᶠ i in atTop, ∀ t : ℝ, (T i : ℝ) + 1 ≤ t →
      ∀ s ∈ Icc (-1 : ℝ) 1, S i (t + s) ≤ C * S i t) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ QuietSlices P.α P.a P.b P.raw T r := by
  let r (i : ℕ) := e i + w i * (1 + C * (A + B))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, zero_mul, add_zero] using
      h.base_small.add (h.weight_small.mul_const (1 + C * (A + B)))
  refine ⟨r, hr, ?_⟩
  unfold QuietSlices
  filter_upwards [h.budget, h.slices, h.weight, hshift] with i hb hs hw hc
  intro t ht hd s hu
  obtain ⟨G, J, hg⟩ := hs (t + s) (by linarith only [ht, hu.1])
  obtain ⟨hz, _, ha⟩ := hb t (by linarith only [ht])
  have hcenter : S i t ≤ A + B := by
    have hh : deriv (P.table i) t ≤ 1 := hd
    linarith only [hz, ha, mul_le_mul_of_nonneg_left hh h.slope]
  have hbound := (hc t ht s hu).trans (mul_le_mul_of_nonneg_left hcenter hC)
  exact ⟨G, J, hg.weaken (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hbound 1) hw) _)⟩

/-- At a fixed aperture, the same budget controls the work of the
tested wing and the radius error. The comparison of the tested work
with Z may have an aperture-dependent coefficient. -/
theorem SliceEnergy.coarse (h : SliceEnergy P T Z S e w A B)
    (hD : 0 ≤ D) (hd : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ V u ∧ P.ρ u ≤ D * V u) :
    ∀ᶠ i in atTop, ∀ (W : ℝ → ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ᶠ t in atTop, IntervalIntegrable (fun u => V u * W t (P.scale i * u)) volume 0 1 ∧
        (∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ W t (P.scale i * u)) ∧
        angularWork V W (P.scale i) t ≤ K * Z i t) → CoarseBudget P i D V W := by
  filter_upwards [h.budget, h.slices, h.weight] with i hb hs hw
  intro W K hK hW
  refine ⟨hD, hd, hW.mono (fun _ ht => ⟨ht.1, ht.2.1⟩),
    e i + w i + (K + w i) * A, (K + w i) * B, mul_nonneg (add_nonneg hK hw) h.slope, ?_⟩
  filter_upwards [hW, eventually_ge_atTop (T i : ℝ)] with t ht hlate
  obtain ⟨G, J, hg⟩ := hs _ hlate
  obtain ⟨hz, hS, ha⟩ := hb _ hlate
  refine ⟨_, G, J, hg, ?_⟩
  linarith only [ht.2.2, mul_le_mul_of_nonneg_left ha (add_nonneg hK hw),
    mul_nonneg hK hS, mul_nonneg hw hz]

/-- In particular, the straight or finite-arm term S can be a
nonnegative smoothed scalar reading at each aperture. -/
theorem SliceEnergy.quiet_of_smooth {Y : ℕ → ℝ → ℝ}
    (h : SliceEnergy P T Z (fun i => Loop.smooth P.α (Y i)) e w A B)
    (hn : ∀ᶠ i in atTop, ∀ u, 0 ≤ Y i u)
    (hi : ∀ᶠ i in atTop, ∀ t : ℝ, (T i : ℝ) ≤ t → Loop.Weighted P.α (Y i) t)
    (hm : ∀ᶠ i in atTop, Measurable (Y i)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ QuietSlices P.α P.a P.b P.raw T r := by
  refine h.quiet (C := Real.exp (P.α * 1)) (Real.exp_pos _).le ?_
  filter_upwards [hn, hi, hm] with i hn' hi' hm'
  intro t ht s hs
  exact (hi' t (by linarith only [ht])).shift_le P.kernel hm' hn' (abs_le.mpr hs)

end UniqueCFT.Selection
end
