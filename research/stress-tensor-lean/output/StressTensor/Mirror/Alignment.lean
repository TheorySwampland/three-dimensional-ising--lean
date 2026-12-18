module

public import StressTensor.Mirror.Layer

/-! Fixed microscopic probes need no rate of convergence to the continuum
operator. First choose a small physical input radius, then take the large
lattice-radius limit. The error from the smaller radius is summable after
normalization with the retained lower bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ s t δ ε B α : ℝ} {u : ℕ → Ambient ν} {k : Frame}
    {w : ℝ → Lp ℝ 2 μ.toMeasure} {P : ℝ → ℝ}

theorem eventual_defect (hμ : IsSubsequentialScalingLimit ν p b μ)
    (hs : IsScaleCovariant μ Δ) (r : Realization ν p a μ)
    (hl : ProfileLine (LocalCharacter hμ k) δ w)
    (hr : 0 < s) (h₁ : 4*s ≤ 1) (ht : 4*s ≤ t) (he : expense w δ t * s^(3+δ) < ε)
    (hu : ∀ᶠ j in atTop, u j ∈ unitRim ν k (s / a j)) :
    ∀ᶠ j in atTop, defect (bulkMap μ (w 1)) (bulkMap μ (w t))
      (lifted r j (Q ν (1 / a j) (u j))) (lifted r j (Q ν (t / a j) (u j))) < ε := by
  by_contra hn
  obtain ⟨m, hm, hm'⟩ := exists_seq_forall_of_frequently ((not_eventually.mp hn).and_eventually hu)
  obtain ⟨l, x, hl', hx, hw⟩ := extract_one (r.comp hm) (u := u ∘ m) (fun j => (hm' j).2.2)
  let q := m ∘ l
  let R := r.comp (hm.comp hl')
  have hu' (j : ℕ) : (u ∘ q) j ∈ unitRim ν k (s / (a ∘ q) j) := (hm' (l j)).2
  have hχ := weak_sector hμ R hw hu'
  obtain ⟨hxl, hlim⟩ := layer_limit R hs hr hu' hw
  have h := defect_tendsto (bulkMap μ (w 1)) (bulkMap μ (w t))
    (hlim 1 (by linarith)) (hlim t (by linarith))
  rw [defect_map] at h
  obtain ⟨j, hj⟩ := (h.eventually_lt_const ((hl.defect_le hr hxl hχ hx h₁ ht).trans_lt he)).exists
  exact (hm' (l j)).1 hj

theorem retain_multiple (hB : 1 < B) (ha : 0 < α)
    (hret : ∀ᶠ t : ℝ in atTop, 0 < P t ∧ α * P t ≤ P (B*t)) (m : ℕ) :
    ∀ᶠ R : ℝ in atTop, α^m * P ((B⁻¹)^m * R) ≤ P R := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb := zero_lt_one.trans hB
    have ht : Tendsto (fun R => B⁻¹ * R) atTop atTop :=
      tendsto_id.const_mul_atTop (inv_pos.mpr hb)
    filter_upwards [ht.eventually ih, ht.eventually hret] with R h h'
    rw [pow_succ' α, mul_assoc, pow_succ, mul_assoc _ B⁻¹ R]
    have h'' := h'.2
    rw [mul_inv_cancel_left₀ hb.ne'] at h''
    exact (mul_le_mul_of_nonneg_left h ha.le).trans h''

theorem choose_radius (hB : 1 < B) (hd : 0 < δ)
    (hgap : blockRate B (3+δ/2) < α) (ht : 0 < t) (he : 0 < ε) (K : ℝ) :
    ∃ m : ℕ, 4 * (B⁻¹)^m ≤ 1 ∧ 4 * (B⁻¹)^m ≤ t ∧
      K * ((B⁻¹)^m)^(3+δ) < ε * α^m := by
  have hb := zero_lt_one.trans hB
  have hα := (blockRate_pos hB _).trans hgap
  have hq : blockRate B (3+δ) / α < 1 := by
    rw [div_lt_one hα]
    refine lt_of_le_of_lt ?_ hgap
    unfold blockRate
    exact inv_anti₀ (Real.rpow_pos_of_pos hb _)
      (Real.rpow_le_rpow_of_exponent_le hB.le (by linarith))
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hb).le
    (inv_lt_one_of_one_lt₀ hB)).const_mul 4
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (blockRate_pos hB _).le hα.le) hq).const_mul K
  rw [mul_zero] at h₁ h₂
  obtain ⟨m, hm, hm', hm''⟩ := ((h₁.eventually_le_const zero_lt_one).and
    ((h₁.eventually_le_const ht).and (h₂.eventually_lt_const he))).exists
  refine ⟨m, hm, hm', ?_⟩
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hα m)] at hm''
  rwa [← Real.rpow_natCast_mul (inv_pos.mpr hb).le, mul_comm (m : ℝ),
    Real.rpow_mul_natCast (inv_pos.mpr hb).le, Real.inv_rpow hb.le]

end StressTensor.Mirror
end
