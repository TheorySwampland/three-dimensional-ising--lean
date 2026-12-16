module

public import UniqueCFT.Lattice.Isolated.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An expanding physical disk contains any prescribed number of
lattice radii of a bounded sample. The center is the same lattice
site in every frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep Filter Metric Set MeasureTheory
open QFTModel.Ising3D ContactTransfer Narrow
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem tail_geometry {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {B : Set ℂ} (hB : Window B) (d : ℕ) :
    ∃ L : ℝ, B ⊆ ball 0 L ∧ ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
      let P := sites ω (magnify (N n) B)
      let K := sites ω (magnify (N n) (ball 0 L))
      P ⊆ K ∧ ∃ (o : PlaneSite) (r : ℕ), 0 < r ∧
        (∀ i ∈ P, latticeRadius (planeEmbed i - planeEmbed o) ≤ r) ∧
        (∀ j ∉ K, d*r < latticeRadius (planeEmbed j - planeEmbed o)) := by
  obtain ⟨R,hr⟩ := hB.bounded.exists_norm_le
  let T := max R 1
  have ht : 1 ≤ T := le_max_right _ _
  have ht' : 0 < T := zero_lt_one.trans_le ht
  let L := 2 * ((d:ℝ)*(T+2)) + T + 2
  have hb : B ⊆ ball 0 L := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    refine ((hr z hz).trans (le_max_left R 1)).trans_lt ?_
    have h : 0 ≤ (d:ℝ)*(T+2) := by positivity
    change T < 2 * ((d:ℝ)*(T+2)) + T + 2
    linarith
  refine ⟨L,hb,ae_of_all _ fun ω => ?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop ‖position ω 0‖)] with n hn ho
  have hp := zero_lt_one.trans_le hn
  have hp' := inv_pos.mpr hp
  let y (i : PlaneSite) := (N n)⁻¹ • position ω i
  have h0 : ‖y 0‖ ≤ 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg hp'.le,inv_mul_le_iff₀ hp,mul_one]
    exact ho
  let r := ⌈N n * (T+1)⌉₊
  have hr' : N n*(T+1) ≤ (r:ℝ) := Nat.le_ceil _
  have hr0 : 0 < r := Nat.cast_pos.mp ((by positivity : 0 < N n * (T+1)).trans_le hr')
  have hr1 : (N n)⁻¹ * (r:ℝ) ≤ T+2 := by
    apply (inv_mul_le_iff₀ hp).mpr
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ N n * (T+1))).le.trans
    linarith only [hn]
  have hk := ((window_ball 0 L).magnify hp).bounded
  refine ⟨sites_mono hk (image_mono hb) ω,0,r,hr0,?_,?_⟩
  · intro i hi
    have hz : y i ∈ B := (mem_magnify_iff hp).mp ((mem_sites (hB.magnify hp).bounded).mp hi)
    have hi' : dist (y i) (y 0) ≤ T+1 := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add ((hr _ hz).trans (le_max_left _ _)) h0)
    exact Nat.cast_le.mp (((inv_mul_le_iff₀ hp).mp
      ((radius_le_distance hp' ω i 0).trans hi')).trans hr')
  · intro j hj
    apply lt_of_not_ge
    intro h
    apply hj
    rw [mem_sites hk,mem_magnify_iff hp,mem_ball,dist_zero_right]
    have hj' : (N n)⁻¹ * (latticeRadius (planeEmbed j - planeEmbed 0) : ℝ) ≤
        (d : ℝ)*(T+2) := by
      apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hp'.le)
      rw [Nat.cast_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg d)
    have hdist : dist (y j) (y 0) ≤ 2*((d:ℝ)*(T+2)) :=
      (distance_le_radius hp' ω j 0).trans (mul_le_mul_of_nonneg_left hj' two_pos.le)
    change ‖y j‖ < L
    unfold L
    have ht' := dist_triangle (y j) (y 0) 0
    rw [dist_zero_right,dist_zero_right] at ht'
    linarith only [h0,hdist,ht,ht']

end UniqueCFT.Isolated
end
