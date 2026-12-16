module

public import UniqueCFT.Conformal.Domain.SharpDomain

/-! Essential self-adjointness from a small heat commutator. A vector in
the adjoint graph can be approximated in both coordinates by applying
the same heat regularization. No resolvent calculus is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open Filter Set GNS.Spectrum
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {S : Heat U} {A : E → E}

def SmallCommutator (S : Heat U) (A : E → E) : Prop :=
  ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ b t ∧ ∀ x ∈ core S, ‖A (S.T t x) - S.T t (A x)‖ ≤ b t * ‖x‖

variable (hU : PositiveSpectrum U)

theorem norm_of_core {x : E} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ z ∈ core (groupHeat hU), ‖⟪z,x⟫_ℂ‖ ≤ ‖z‖ * B) : ‖x‖ ≤ B := by
  have hu (z : E) : ‖⟪z,x⟫_ℂ‖ ≤ ‖z‖ * B := by
    refine le_of_tendsto_of_tendsto
      (((groupHeat_tendsto hU z).inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))).norm)
      ((groupHeat_tendsto hU z).norm.mul_const B) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact h _ (mem_core _ ht z)
  by_cases hx : x = 0
  · simpa only [hx, norm_zero] using hB
  · have he := hu x
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq] at he
    exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hx)

theorem adjoint_bound (ha : Symmetric (groupHeat hU) A) {x y : E}
    (hp : (x,y) ∈ adjoint (groupHeat hU) A) {t b : ℝ} (ht : 0 < t) (hb₀ : 0 ≤ b)
    (hb : ∀ z ∈ core (groupHeat hU),
      ‖A ((groupHeat hU).T t z) - (groupHeat hU).T t (A z)‖ ≤ b * ‖z‖) :
    ‖A ((groupHeat hU).T t x) - (groupHeat hU).T t y‖ ≤ b * ‖x‖ := by
  apply norm_of_core hU (mul_nonneg hb₀ (norm_nonneg x))
  intro z hz
  have he : ⟪A ((groupHeat hU).T t z), x⟫_ℂ = ⟪(groupHeat hU).T t z,y⟫_ℂ :=
    hp _ (mem_core _ ht z)
  rw [inner_sub_right, ← ha _ hz _ (mem_core _ ht _), ← heat_inner hU ht.le,
    ← heat_inner hU ht.le, ← he, ← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_sub_rev]
  exact (mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)).trans_eq (by ring)

theorem close_adjoint (ha : Symmetric (groupHeat hU) A)
    (hc : SmallCommutator (groupHeat hU) A) :
    closure (graph (groupHeat hU) A) = adjoint (groupHeat hU) A := by
  refine Subset.antisymm ha.subset ?_
  rintro ⟨x,y⟩ hp
  obtain ⟨b, hb, h⟩ := hc
  have h₁ : Tendsto (fun t => A ((groupHeat hU).T t x) - (groupHeat hU).T t y)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := hb.mul_const ‖x‖
    rw [zero_mul] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [h, self_mem_nhdsWithin] with t ht' (ht : 0 < t)
    exact adjoint_bound hU ha hp ht ht'.1 ht'.2
  have h₂ := h₁.add (groupHeat_tendsto hU y)
  simp only [sub_add_cancel, zero_add] at h₂
  refine mem_closure_of_tendsto ((groupHeat_tendsto hU x).prodMk_nhds h₂) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ⟨_, mem_core _ ht _, rfl⟩

end UniqueCFT.Diamond.Domain.Magnetic
end
