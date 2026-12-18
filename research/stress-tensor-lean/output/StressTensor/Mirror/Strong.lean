module

public import StressTensor.Mirror.Alignment

/-!
# Normalized strong prediction on every shell of a given coupling

The scalar is chosen at radius one, independently of the target shell.
Its modulus converges to a fixed positive value. A single signed test
will therefore suffice to choose the orientation.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t δ B κ : ℝ} {k : Frame} {w : ℝ → Lp ℝ 2 μ.toMeasure}
    {U : Finset Site} {Z : SpinConfiguration → ℝ}

def magnitude (ν : CriticalState) (hZ : SpinLocal U Z) (R : ℝ) :=
  ‖forecast ν hZ R‖

def relative (r : Realization ν p a μ) (hZ : SpinLocal U Z) (t : ℝ) (j : ℕ) :=
  (magnitude ν hZ (1/a j))⁻¹ • lifted r j (forecast ν hZ (t / a j))

def orientation (r : Realization ν p a μ) (hZ : SpinLocal U Z)
    (w : ℝ → Lp ℝ 2 μ.toMeasure) (j : ℕ) :=
  factor (bulkMap μ (w 1)) (relative r hZ 1 j)

theorem reciprocal {a : ℕ → ℝ} (ha : IsVanishingMesh a) :
    Tendsto (fun j => 1 / a j) atTop atTop := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩)

variable (r : Realization ν p a μ) (hZ : SpinLocal U Z)

theorem relative_norm (hp : ∀ᶠ R : ℝ in atTop, 0 < magnitude ν hZ R) :
    ∀ᶠ j in atTop, ‖relative r hZ 1 j‖ = 1 := by
  filter_upwards [(reciprocal r.limit.1).eventually hp] with j hj
  rw [relative, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj), LinearIsometry.norm_map]
  exact inv_mul_cancel₀ hj.ne'

include r in
theorem relative_layer {s α : ℝ} (ha : 0 < α)
    (hk : Character k Z) (hp : ∀ᶠ R : ℝ in atTop, 0 < magnitude ν hZ R)
    (hu : ∀ᶠ R : ℝ in atTop, α * magnitude ν hZ (s * R) ≤ magnitude ν hZ R) :
    ∀ᶠ j in atTop, α • ((magnitude ν hZ (1 / a j))⁻¹ • forecast ν hZ (s / a j))
      ∈ unitRim ν k (s / a j) := by
  filter_upwards [(reciprocal r.limit.1).eventually (hp.and hu)] with j hj
  obtain ⟨hp', hu'⟩ := hj
  rw [mul_one_div] at hu'
  refine ⟨((forecast_on_rim ν (s/a j) hZ hk).smul _).smul _, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp'), inv_mul_eq_div, ← mul_div_assoc, div_le_one hp']
  exact hu'

theorem projected_layer {s α : ℝ} (hs : 0 < s) :
    ∀ᶠ j in atTop, ∀ u : ℝ, s ≤ u →
      lifted r j (Q ν (u/a j)
        (α • ((magnitude ν hZ (1/a j))⁻¹ • forecast ν hZ (s/a j)))) =
        α • relative r hZ u j := by
  have ht : Tendsto (fun j => s/a j) atTop atTop := by
    simpa only [mul_one_div] using (reciprocal r.limit.1).const_mul_atTop hs
  filter_upwards [ht.eventually (inside_eventually U)] with j hj u hu
  have he := div_le_div_of_nonneg_right hu (r.limit.1.1 j).le
  simp only [forecast, relative, map_smul, Q_tower ν hZ hj he]

variable {hμ : IsSubsequentialScalingLimit ν p b μ} (hs : IsScaleCovariant μ Δ)
    (hl : ProfileLine (LocalCharacter hμ k) δ w) (hpar : Admissible B κ δ)
    (hk : Character k Z)
    (hret : ∀ᶠ R : ℝ in atTop, 0 < magnitude ν hZ R ∧
      threshold B κ * magnitude ν hZ R ≤ magnitude ν hZ (B*R))

include hs hl hpar hk hret

/-- All prediction radii share the coefficient selected at radius one. -/
theorem relative_alignment (ht : 0 < t) :
    Tendsto (fun j => relative r hZ t j -
      orientation r hZ w j • bulkMap μ (w t)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨m, hm, hm', hm''⟩ := choose_radius hpar.one_lt hpar.gain hpar.gap ht he (expense w δ t)
  let s := (B⁻¹)^m
  let α := (threshold B κ)^m
  have hs' : 0 < s := pow_pos (inv_pos.mpr (zero_lt_one.trans hpar.one_lt)) _
  have ha : 0 < α := pow_pos hpar.threshold_pos _
  have hu := retain_multiple hpar.one_lt hpar.threshold_pos hret m
  have hsmall := relative_layer r hZ ha hk (hret.mono fun _ h => h.1) hu
  have h := eventual_defect hμ hs r hl hs' hm hm' hm'' hsmall
  filter_upwards [h, projected_layer r hZ (α := α) hs'] with j hj hj'
  have h₀ : s ≤ 4*s := le_mul_of_one_le_left hs'.le (by norm_num)
  rw [hj' 1 (h₀.trans hm), hj' t (h₀.trans hm'), defect_scale _ _ _ _ ha.le,
    mul_comm ε] at hj
  rw [dist_zero_right]
  exact (mul_lt_mul_iff_right₀ ha).mp hj

theorem orientation_abs :
    Tendsto (fun j => |orientation r hZ w j|) atTop (𝓝 ‖w 1‖⁻¹) := by
  have he := (relative_alignment r hZ hs hl hpar hk hret one_pos).norm
  rw [norm_zero] at he
  have hn : 0 < ‖bulkMap μ (w 1)‖ := by rw [LinearIsometry.norm_map]; exact hl.positive one_pos
  have ht := factor_abs_limit hn (u := relative r hZ 1)
    (tendsto_const_nhds.congr' ((relative_norm r hZ (hret.mono fun _ h => h.1)).mono fun _ hj => hj.symm)) he
  rw [LinearIsometry.norm_map] at ht
  exact ht

end StressTensor.Mirror
end
