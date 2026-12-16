module

public import UniqueCFT.Conformal.Pressure.Cost.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Addition of positive translation energies

For the product axis the loss is the average of two doubled-time
losses plus half a squared distance. A second bound on that distance
gives equality in the limit. Infinite energies are allowed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter
open scoped ENNReal Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B C : TubeAxis H} {U V W : Flow (Motion H)}

private theorem loss_error (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    {u : ℝ} (hu : 0 < u) (x : H) :
    ‖x - heat A u x‖^2 = 2 * loss A x u - loss A x (u+u) := by
  rw [norm_sub_sq (𝕜 := ℂ), loss_double h x hu.le, loss]
  change ‖x‖^2 - 2 * (⟪x,heat A u x⟫_ℂ).re + ‖heat A u x‖^2 = _
  ring

omit [InnerProductSpace ℂ H] in
private theorem dist_bound (x y z : H) :
    ‖y-z‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖x-z‖^2 := by
  have hh := norm_sub_le (x-z) (x-y)
  rw [sub_sub_sub_cancel_left] at hh
  have hg := pow_le_pow_left₀ (norm_nonneg _) hh 2
  linarith only [hg, sq_nonneg (‖x-y‖ - ‖x-z‖)]

variable (ha : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    (hb : ∀ t : ℝ, ∀ x, B.act t x = V t x)
    (hc : ∀ t : ℝ, ∀ x, C.act t x = W t x)
    (hp : ∀ t : ℝ, ∀ x, C.act t x = A.act t (B.act t x))

include ha hb hp in
theorem product_loss {u : ℝ} (hu : 0 < u) (x : H) :
    2 * loss C x u = loss A x (u+u) + loss B x (u+u) +
      ‖heat A u x - heat B u x‖^2 := by
  rw [loss_double ha x hu.le, loss_double hb x hu.le, loss, heat_product hp hu.le,
    heat_inner ha hu.le, norm_sub_sq (𝕜 := ℂ)]
  change 2 * (‖x‖^2 - (⟪heat A u x,heat B u x⟫_ℂ).re) =
    _ + (‖heat A u x‖^2 - 2 * (⟪heat A u x,heat B u x⟫_ℂ).re + ‖heat B u x‖^2)
  ring

include ha hb hc hp in
theorem product_rate {u : ℝ} (hu : 0 < u) (x : H) :
    (rate A x (u+u) + rate B x (u+u) ≤ rate C x u) ∧
      rate C x u + (rate A x (u+u) + rate B x (u+u)) ≤
        (rate A x u + rate B x u) + (rate A x u + rate B x u) := by
  have hn (T : TubeAxis H) (F : Flow (Motion H)) (h : ∀ t : ℝ, ∀ y, T.act t y = F t y)
      {r : ℝ} (hr : 0 < r) : 0 ≤ loss T x r / r :=
    div_nonneg (loss_nonneg h x hr.le) hr.le
  have hh := product_loss ha hb hp hu x
  have he := dist_bound x (heat A u x) (heat B u x)
  rw [loss_error ha hu, loss_error hb hu] at he
  rw [← two_mul u] at hh he
  have hd := add_pos hu hu
  have h₁ := hn _ _ ha hd
  have h₂ := hn _ _ hb hd
  have h₃ := hn _ _ ha hu
  have h₄ := hn _ _ hb hu
  have h₅ := hn _ _ hc hu
  unfold rate
  rw [← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add h₃ h₄,
    ← ENNReal.ofReal_add h₅ (add_nonneg h₁ h₂),
    ← ENNReal.ofReal_add (add_nonneg h₃ h₄) (add_nonneg h₃ h₄)]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [← two_mul u]
    field_simp
    linarith only [hh, sq_nonneg ‖heat A u x-heat B u x‖]
  · apply ENNReal.ofReal_le_ofReal
    rw [← two_mul u]
    field_simp
    rw [mul_comm u 2]
    linarith only [hh, he]

include ha hb hc hp in
theorem cost_add (x : H) : cost C x = cost A x + cost B x := by
  have hd : Tendsto (fun u : ℝ => u+u) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [zero_add] using ((show Tendsto (fun u : ℝ => u+u) (𝓝 0) (𝓝 (0+0 : ℝ)) from
          tendsto_id.add tendsto_id).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    · filter_upwards [self_mem_nhdsWithin] with u hu using add_pos hu hu
  have h₁ := (rate_tendsto ha x).add (rate_tendsto hb x)
  have h₂ := rate_tendsto hc x
  have h₃ := h₁.comp hd
  apply le_antisymm
  · by_cases ht : cost A x + cost B x = ⊤
    · rw [ht]; exact le_top
    apply ENNReal.le_of_add_le_add_right ht
    apply le_of_tendsto_of_tendsto (h₂.add h₃) (h₁.add h₁)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (product_rate ha hb hc hp hu x).2
  · apply le_of_tendsto_of_tendsto h₃ h₂
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (product_rate ha hb hc hp hu x).1

end UniqueCFT.Entropy.Pressure
end
