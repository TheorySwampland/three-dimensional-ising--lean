module

public import UniqueCFT.Lattice.Isolated.ExteriorShell
public import UniqueCFT.Entropy.Curve.ProbeMean
import UniqueCFT.Lattice.ContactTransfer.Margin
import UniqueCFT.Lattice.Narrow.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The omitted exterior has uniformly small information at every
magnification at least one, with no exceptional frames. Centering the
lattice shell at an occupied site removes any dependence on the
translation of the observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Filter Metric QFTModel.Ising3D Narrow
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem tail_uniform (ν : CriticalState) {B : Set ℂ} (hb : Window B)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, B ⊆ ball 0 L ∧ ∀ N : ℝ, 1 ≤ N → ∀ ω,
      planeEntropy ν (sitesAt N ω B) + planeEntropy ν (sitesAt N ω (ball 0 L)) -
        planeEntropy ν (sitesAt N ω (ball 0 L) \ sitesAt N ω B) ≤ ε := by
  obtain ⟨d,h⟩ := Isolated.exterior_ratio ν he
  obtain ⟨R,hR⟩ := hb.bounded.exists_norm_le
  let s := max R 1
  have hs : 0 < s := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (2*((d:ℝ)*(2*s+1))+s)] with L hL
  have hj : B ⊆ ball 0 L := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    exact ((hR z hz).trans (le_max_left _ _)).trans_lt
      ((le_add_of_nonneg_left (by positivity)).trans_lt hL)
  refine ⟨hj,?_⟩
  intro N hn ω
  have hp := zero_lt_one.trans_le hn
  have hp' := inv_pos.mpr hp
  let y (i : PlaneSite) := N⁻¹ • position ω i
  have hB (i) (hi : i ∈ sitesAt N ω B) : ‖y i‖ ≤ s :=
    (hR _ ((ContactTransfer.mem_magnify_iff hp).mp
      ((mem_sites (hb.magnify hp).bounded).mp hi))).trans (le_max_left _ _)
  rcases (sitesAt N ω B).eq_empty_or_nonempty with hz|⟨o,ho⟩
  · rw [hz,planeEntropy_empty,zero_add,Finset.sdiff_empty,sub_self]
    exact he.le
  let r := ⌈N * (2*s)⌉₊
  have hr : N*(2*s) ≤ (r : ℝ) := Nat.le_ceil _
  have hr₀ : 0 < r := Nat.cast_pos.mp ((by positivity : 0 < N*(2*s)).trans_le hr)
  have hr₁ : N⁻¹ * (r:ℝ) ≤ 2*s+1 := by
    apply (inv_mul_le_iff₀ hp).mpr
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ N * (2*s))).le.trans ?_
    linarith only [hn]
  have hk := ((window_ball 0 L).magnify hp).bounded
  refine h o r hr₀ (sites_mono hk (image_mono hj) ω) ?_ ?_
  · intro i hi
    have hd : dist (y i) (y o) ≤ 2*s := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith only [hB i hi,hB o ho])
    exact Nat.cast_le.mp (((inv_mul_le_iff₀ hp).mp
      ((radius_le_distance hp' ω i o).trans hd)).trans hr)
  intro j hj'
  apply lt_of_not_ge
  intro ht
  apply hj'
  rw [sitesAt,mem_sites hk,ContactTransfer.mem_magnify_iff hp,mem_ball,dist_zero_right]
  have hj₁ : N⁻¹ * (latticeRadius (planeEmbed j - planeEmbed o) : ℝ) ≤
      (d:ℝ)*(2*s+1) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hp'.le)
    rw [Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hr₁ (Nat.cast_nonneg d)
  have hd : dist (y j) (y o) ≤ 2*((d:ℝ)*(2*s+1)) :=
    (distance_le_radius hp' ω j o).trans (mul_le_mul_of_nonneg_left hj₁ two_pos.le)
  have ht' := dist_triangle (y j) (y o) 0
  rw [dist_zero_right,dist_zero_right] at ht'
  exact ht'.trans_lt ((add_le_add hd (hB o ho)).trans_lt hL)

end UniqueCFT.Entropy.Sweep.Curve
end
