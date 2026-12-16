module

public import UniqueCFT.Geometry.Collar.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed relative thickness works for every absolute radius.
The guard parameter is chosen independently of the mesh sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Filter
open scoped Topology

variable {t η c x s : ℝ}

theorem eventually_thin (hc : c ∈ Ioo (0:ℝ) 1) (he : (1+c^2)*t = 2*c)
    (hη : 0 < η) (hl : -1 < t-η) (hu : t+η < 1) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s > 0, Thin s ((1+x)*s) t η c := by
  have hx : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hp : 0 < η^2 := by positivity
  filter_upwards [self_mem_nhdsWithin,(hx.const_mul 4096).eventually_lt_const
    (show (4096:ℝ)*0 < η^2 by linarith only [hp]),
    ((hx.const_add 1).const_mul c).eventually_lt_const
      (show c*(1+0)<1 by simpa using hc.2)]
    with x (hx : 0 < x) (ha : 4096*x < η^2) (hb : c*(1+x) < 1) s hs
  refine ⟨⟨hs,by linarith only [mul_pos hx hs],hη,hl,hu⟩,hc,he,?_,?_⟩
  · simpa only [one_mul,mul_assoc] using mul_lt_mul_of_pos_right hb hs
  linarith only [mul_lt_mul_of_pos_right ha hs,mul_pos hp (mul_pos hx hs)]

theorem length_relative (hη : 0 < η) (hx : 0 < x) (hs : 0 < s) :
    length s ((1+x)*s) η ≤ 64/η*x := by
  rw [length]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg x) hs.le]

theorem exists_shift (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioo (0:ℝ) 1, (1+c^2)*t = 2*c := by
  let f : ℝ → ℝ := fun c => 2*c-(1+c^2)*t
  have ho : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by simp only [f]; linarith only [ht.1]
  have h₁ : 0 < f 1 := by simp only [f]; linarith only [ht.2]
  obtain ⟨c,hc,hh⟩ := intermediate_value_Icc zero_le_one ho.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨h₀.le,h₁.le⟩)
  have hp : 0 < c := hc.1.lt_of_ne (by intro he; exact h₀.ne (he ▸ hh))
  have hu : c < 1 := hc.2.lt_of_ne (by intro he; exact h₁.ne' (he ▸ hh))
  exact ⟨c,⟨hp,hu⟩,(sub_eq_zero.mp hh).symm⟩

end UniqueCFT.Geometry.Collar.Band
end
