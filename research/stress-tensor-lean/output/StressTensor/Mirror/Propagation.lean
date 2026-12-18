module

public import StressTensor.Mirror.Growth
public import StressTensor.Mirror.Transfer
public import StressTensor.Mirror.Cube

/-!
# One fixed dilation in the two lattice mirror sectors

Apply strong convergence only at the fixed dilations B and B². All
estimates are then uniform in the initial radius and the inner input.
The resulting real-radius lower bound needs only one growing progression.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Mixing
open NormedSpace (normalize)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {k : Frame} {B κ δ : ℝ} {U : Finset Site} {Z : SpinConfiguration → ℝ}

theorem Admissible.one_lt (h : Admissible B κ δ) : 1 < B := by linarith only [h.large]

theorem Admissible.threshold_pos (h : Admissible B κ δ) : 0 < threshold B κ :=
  div_pos h.positive (pow_pos (zero_lt_one.trans h.one_lt) _)

theorem inside_eventually (U : Finset Site) : ∀ᶠ t : ℝ in atTop, Inside t U := by
  filter_upwards [eventually_ge_atTop ((U.sup latticeRadius : ℕ) : ℝ)] with t ht
  exact fun i hi => (Finset.le_sup (f := latticeRadius) hi).trans (Nat.le_floor ht)

theorem normalized_forecast (hZ : SpinLocal U Z) (t s : ℝ) (hz : Inside t U) (ht : t ≤ s) :
    ‖Q ν s (normalize (forecast ν hZ t))‖ =
      ‖forecast ν hZ s‖ / ‖forecast ν hZ t‖ := by
  rw [NormedSpace.normalize, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]
  simp only [forecast, Q_tower ν hZ hz ht]

variable (hμ : IsSubsequentialScalingLimit ν p b μ)
    (hf : IsFullScalingLimit ν p μ)
    (hc : ∀ {a : ℕ → ℝ} (r : Realization ν p a μ), Kernel.Cubic r)
    (hline : Shear.CubeLine (LocalCharacter hμ k) δ)

include hμ hf hc hline

theorem compact_line (hB : 4 ≤ B) :
    CompactLine ν k B (Lp ℝ 2 μ.toMeasure) (leading B) (remainder B δ) := by
  intro t ht u v hu hv
  obtain ⟨w, x, y, hw, hx, hy, hlim⟩ := pair_limit hμ hf hc ht hu hv
  exact ⟨w, Shear.cube B x, Shear.cube B y, hw,
    pair_of_cube hline hB ⟨hx.1, hx.2.1, hx.2.2⟩ ⟨hy.1, hy.2.1, hy.2.2⟩,
    hlim B (by linarith)⟩

theorem uniform_gain (hpar : Admissible B κ δ) :
    ∀ᶠ t : ℝ in atTop, ∀ v ∈ unitRim ν k t,
      threshold B κ ≤ ‖Q ν (B*t) v‖ →
        2 * threshold B κ * ‖Q ν (B*t) v‖ ≤ ‖Q ν (B*(B*t)) v‖ := by
  by_contra hn
  obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hbad
  choose v hv hlo hbad using hbad
  obtain ⟨w, _, y, _, _, hy, hlim⟩ := pair_limit hμ hf hc ht hv hv
  have h₁ := (hlim B hpar.one_lt).1
  have h₂ := (hlim (B*B) (hpar.one_lt.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hpar.one_lt).le hpar.one_lt.le))).1
  have hgood := ge_of_tendsto h₁ (Eventually.of_forall fun j => hlo (w j))
  have he := improved_retention hline hpar ⟨hy.1, hy.2.1, hy.2.2⟩ hgood
  obtain ⟨j, hj⟩ := (((h₁.const_mul (2 * threshold B κ)).eventually_lt h₂) he).exists
  rw [mul_assoc B B] at hj
  exact (hbad (w j)).not_ge hj.le

theorem uniform_propagation (hpar : Admissible B κ δ) :
    ∀ᶠ t : ℝ in atTop, ∀ (S : Finset Site) (F : SpinConfiguration → ℝ) (hF : SpinLocal S F),
      Character k F → Inside t S →
      threshold B κ * ‖forecast ν hF t‖ ≤ ‖forecast ν hF (B*t)‖ →
      2 * threshold B κ * ‖forecast ν hF (B*t)‖ ≤ ‖forecast ν hF (B*(B*t))‖ := by
  filter_upwards [uniform_gain hμ hf hc hline hpar, eventually_gt_atTop (0:ℝ)] with t he ht
  intro S F hF hx hs hret
  have hbt : t ≤ B*t := le_mul_of_one_le_left ht.le hpar.one_lt.le
  have hbb : B*t ≤ B*(B*t) := le_mul_of_one_le_left (ht.le.trans hbt) hpar.one_lt.le
  rcases (norm_nonneg (forecast ν hF t)).eq_or_lt with hz | hp
  · have hzero : ‖forecast ν hF (B*t)‖ = 0 :=
      le_antisymm ((Q_antitone ν hF hs hbt).trans hz.ge) (norm_nonneg _)
    rw [hzero, mul_zero]
    exact norm_nonneg _
  have h := he _ (forecast_on_rim ν t hF hx).normalized
  rw [normalized_forecast hF _ _ hs hbt, normalized_forecast hF _ _ hs (hbt.trans hbb),
    le_div_iff₀ hp, ← mul_div_assoc, div_le_div_iff_of_pos_right hp] at h
  exact h hret

theorem propagation (hpar : Admissible B κ δ) (hZ : SpinLocal U Z) (hZk : Character k Z) :
    Propagates (fun t => ‖forecast ν hZ t‖) B (threshold B κ) := by
  filter_upwards [uniform_propagation hμ hf hc hline hpar, inside_eventually U] with t h hi
  exact h U Z hZ hZk hi

theorem retention (hpar : Admissible B κ δ) (hZ : SpinLocal U Z) (hZk : Character k Z)
    (hg : Growth (fun t => ‖forecast ν hZ t‖) B (threshold B κ)) :
    ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν hZ t‖ ∧
      threshold B κ * ‖forecast ν hZ t‖ ≤ ‖forecast ν hZ (B*t)‖ := by
  apply hg.retention hpar.one_lt hpar.threshold_pos (propagation hμ hf hc hline hpar hZ hZk)
  filter_upwards [inside_eventually U] with s hs
  exact ⟨norm_nonneg _, fun _ ht => Q_antitone ν hZ hs ht⟩

end StressTensor.Mirror
end
