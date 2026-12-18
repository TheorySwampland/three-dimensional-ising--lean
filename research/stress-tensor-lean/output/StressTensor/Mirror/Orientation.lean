module

public import StressTensor.Mirror.Strong

/-! One nonzero signed pairing orients a complete family of strongly
predicted shells. Only its sign is used, so the normalization of the
witness can be different from the normalization of the main input. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem signed_limit {u v : ℕ → E} {x y : E} {q : ℕ → ℝ} {σ b : ℝ}
    (hsign : σ = 1 ∨ σ = -1) (hb : 0 < b)
    (ha : Tendsto (fun j => |q j|) atTop (𝓝 b))
    (hu : Tendsto (fun j => u j - q j • x) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 y)) (hp : 0 < σ * ⟪x,y⟫)
    (hpair : ∀ᶠ j in atTop, 0 ≤ ⟪u j, v j⟫) :
    Tendsto q atTop (𝓝 (σ * b)) := by
  have ht := (hu.inner (𝕜 := ℝ) hv).sub
    ((ha.const_mul σ).mul ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) hv))
  rw [inner_zero_left, zero_sub] at ht
  have hn : -(σ*b*⟪x,y⟫) < 0 := by
    rw [mul_comm σ b, mul_assoc]
    exact neg_neg_of_pos (mul_pos hb hp)
  refine (ha.const_mul σ).congr' ?_
  filter_upwards [hpair, ht.eventually_lt_const hn] with j h₁ h₂
  rw [inner_sub_left, real_inner_smul_left] at h₂
  have aux : q j ≠ -(σ*|q j|) := by
    intro he
    rw [show q j * ⟪x,v j⟫ = -(σ * |q j|) * ⟪x,v j⟫ from congrArg (· * ⟪x,v j⟫) he,
      neg_mul] at h₂
    linarith
  rcases hsign with rfl | rfl
  · rw [one_mul]
    rcases le_total 0 (q j) with h | h
    · exact abs_of_nonneg h
    exact (aux (by rw [one_mul, abs_of_nonpos h, neg_neg])).elim
  rw [neg_one_mul]
  rcases le_total (q j) 0 with h | h
  · rw [abs_of_nonpos h, neg_neg]
  exact (aux (by rw [neg_one_mul, abs_of_nonneg h, neg_neg])).elim

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t δ B κ σ : ℝ} {k : Frame} {w : ℝ → Lp ℝ 2 μ.toMeasure}
    {U : Finset Site} {Z : SpinConfiguration → ℝ}

/-- One exterior observation with prescribed sign, on a given realization. -/
def SignedTest (r : Realization ν p a μ) (hZ : SpinLocal U Z)
    (w : ℝ → Lp ℝ 2 μ.toMeasure) (σ : ℝ) : Prop :=
  ∃ (s : ℝ) (y : Lp ℝ 2 μ.toMeasure) (v : ℕ → Lp ℝ 2 (law μ)), 0 < s ∧
    Tendsto v atTop (𝓝 (bulkMap μ y)) ∧ 0 < σ * ⟪w s, y⟫ ∧
    ∀ᶠ j in atTop, 0 ≤ ⟪relative r hZ s j, v j⟫

variable {hμ : IsSubsequentialScalingLimit ν p b μ}

theorem oriented_limit (r : Realization ν p a μ)
    (hf : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hl : ProfileLine (LocalCharacter hμ k) δ w) (hpar : Admissible B κ δ)
    (hZ : SpinLocal U Z) (hk : Character k Z)
    (hg : Growth (magnitude ν hZ) B (threshold B κ))
    (hsign : σ = 1 ∨ σ = -1) (htest : SignedTest r hZ w σ)
    (ht : 0 < t) :
    Tendsto (relative r hZ t) atTop (𝓝 (bulkMap μ ((σ / ‖w 1‖) • w t))) := by
  have hret := retained hf hs hl.line hpar hZ hk hg
  have h₁ {q : ℝ} (hq : 0 < q) := relative_alignment r hZ hs hl hpar hk hret hq
  have h₂ := orientation_abs r hZ hs hl hpar hk hret
  obtain ⟨s, y, v, hs', hv, hp, hpair⟩ := htest
  have hy : 0 < σ * ⟪bulkMap μ (w s), bulkMap μ y⟫ := by
    rwa [LinearIsometry.inner_map_map]
  have ho := signed_limit hsign (inv_pos.mpr (hl.positive one_pos)) h₂ (h₁ hs') hv hy hpair
  simpa only [sub_add_cancel, zero_add, map_smul, div_eq_mul_inv] using
    (h₁ ht).add (ho.smul_const (bulkMap μ (w t)))

end StressTensor.Mirror
end
