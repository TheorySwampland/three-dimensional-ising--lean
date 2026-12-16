module

public import UniqueCFT.Geometry.Wedge.Apex
import Mathlib.Tactic.Linarith

/-! Every compact set inside a cut remains captured under small
quadratically weighted changes of the profile. This assertion is
purely geometric and needs no regularity of the cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Filter Set
open scoped Topology

variable {h : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {p : Point}

theorem parabolic_room (hp : p ∈ region h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, h y + ε*(1+y^2) ≤ cover p y := by
  obtain ⟨d,hd,he⟩ := earlier hp
  have hq := pos_of_mem hp
  let a := (p.1)⁻¹ - (p.1 + d)⁻¹
  have ha : 0 < a := sub_pos.mpr (by
    simpa only [one_div] using one_div_lt_one_div_of_lt hq (lt_add_of_pos_right _ hd))
  let ε := min (d/(1+2*p.2.1^2)) (a/2)
  have ht : 0 < ε := lt_min (by positivity) (half_pos ha)
  refine ⟨ε,ht,?_⟩
  intro y
  have h₁ : ε * (1 + 2*p.2.1^2) ≤ d :=
    (le_div_iff₀ (by positivity : 0 < 1+2*p.2.1^2)).mp (min_le_left ..)
  have h₂ : ε * 2 ≤ a := (le_div_iff₀ two_pos).mp (min_le_right ..)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (p.2.1-y))
  have h₄ : ε*(1+y^2) ≤ d + a*(p.2.1-y)^2 := by
    linarith only [h₁,h₃,mul_nonneg ht.le (sq_nonneg (2*p.2.1-y))]
  have h₅ := le_cover he y
  simp only [cover,div_eq_mul_inv] at h₅ ⊢
  unfold a at h₄
  linarith only [h₄,h₅]

theorem local_capture
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2))
    (hp : p ∈ region h) :
    ∃ T : Set Point, IsOpen T ∧ p ∈ T ∧ ∀ᶠ n in atTop, T ⊆ region (g n) := by
  obtain ⟨d,hd,hq⟩ := earlier hp
  obtain ⟨ε,hε,hc⟩ := parabolic_room hq
  refine ⟨_,isOpen_region _,future_subset _ (mem_future_earlier (pos_of_mem hp) hd),?_⟩
  filter_upwards [he ε hε] with n hn
  apply region_anti
  intro x
  exact le_trans (b := h x + ε*(1+x^2)) (by linarith only [(abs_le.mp (hn x)).2]) (hc x)

theorem compact_capture
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2))
    {K : Set Point} (hk : IsCompact K) (hs : K ⊆ region h) :
    ∀ᶠ n in atTop, K ⊆ region (g n) := by
  choose T ho hi ht using fun p : K => local_capture he (hs p.property)
  obtain ⟨s,hcover⟩ := hk.elim_finite_subcover T ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hi _⟩)
  have hu : ∀ᶠ n in atTop, ∀ i ∈ s, T i ⊆ region (g n) :=
    s.finite_toSet.eventually_all.mpr (fun i _ => ht i)
  filter_upwards [hu] with n hn
  intro p hp
  obtain ⟨i,hi,hp'⟩ := mem_iUnion₂.mp (hcover hp)
  exact hn i hi hp'

end UniqueCFT.Entropy.Pressure.Budget
end
