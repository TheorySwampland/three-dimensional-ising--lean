module

public import StressTensor.Affine.Collision.Limit

/-! Exterior estimates at all scales for the critical state. Effective
radius one charges a constant cost and needs no silent shell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Filter MeasureTheory

def shell (t : ℕ) : ℕ := if t = 1 then 0 else t

variable {ν : CriticalState} {x y z e : Site} {t r s U T : ℕ}

theorem Converges.unresolved {f : ∀ N : ℕ, Test (box N)}
    {F : SpinConfiguration → ℝ} {M : ℝ} (h : Converges ν f F)
    (hf : ∀ N σ, |f N σ| ≤ M) : Exterior ν x r F M := by
  intro S H ht _
  refine le_of_tendsto_of_tendsto (h ht).abs ((tendsto_box_average ν ht.abs).const_mul M) ?_
  refine Eventually.of_forall fun N => (abs_average_le _ _ _).trans ?_
  dsimp only
  rw [← average_mul_scalar]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left ?_ (DSS.mass_pos _ _ _).le) (DSS.part_pos _ _).le
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (hf N σ) (abs_nonneg _)

theorem shell_eq (h : 4 ≤ t) : shell t = t := by simp [shell, show t ≠ 1 by omega]

namespace Tool

variable (u : Tool ν)

theorem diff_bound (ht : t = 1 ∨ 4 ≤ t) (he : latticeRadius e ≤ 2) :
    Exterior ν x (shell t) (diff x e) (u.A * Real.sqrt (density ν t) / t) := by
  rcases ht with rfl | ht
  · rw [Nat.cast_one, div_one]
    exact Converges.unresolved ((diff_exact x e).limit ν) fun N σ =>
      (step_le_two _ _ _ σ).trans ((by norm_num : (2 : ℝ) ≤ 4).trans u.atom)
  rw [shell_eq ht]
  apply Converges.exterior ((diff_exact x e).limit ν)
  filter_upwards [eventually_subset_box (translate x (box t))] with N hn
  exact ⟨step_local _ _ ht he, u.step hn ht he⟩

theorem reference_bound (hp : Inner x y t r) (he : latticeRadius e ≤ 2) :
    |Collision.mean ν x y e| ≤ u.pairCost t := by
  apply le_of_tendsto (Converges.mean ((product_exact x y e).limit ν)).abs
  filter_upwards [eventually_subset_box (translate x (box r))] with N hn
  exact u.mean hp hn he

theorem residual_bound (hp : EvenRule u.b x y t r s) (he : latticeRadius e ≤ 2) :
    Exterior ν x (shell s) (residual ν x y e)
      (u.C * (density ν s / density ν r) * u.pairCost t) := by
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨hp, hs⟩
  · exact Converges.unresolved (fluct_converges ν x y e) fun N σ =>
      (fluct_four _ _ _ _ σ).trans u.pair_gap_one
  have hrs := u.mono_radius hs
  have hr := hp.large
  have hy := hp.right
  rw [shell_eq (hr.trans hrs)]
  apply Converges.exterior (fluct_converges ν x y e)
  filter_upwards [eventually_subset_box (translate x (box s))] with N hn
  exact ⟨fluct_local (hr.trans hrs) (by omega) he, u.pair hp hs hn he⟩

theorem centered_bound (hp : (t = 1 ∧ r = 1 ∧ s = 1 ∧ U = 1 ∧ T = 1) ∨
    CenteredRule u.b x y z t r s U T) (he : latticeRadius e ≤ 2) :
    Exterior ν x (shell T) (fun σ => residual ν x y e σ * spinValue σ z)
      (u.C * Real.sqrt (density ν T / density ν U) *
        (u.C * (density ν s / density ν r) * u.pairCost t *
          (u.A * Real.sqrt (density ν s)))) := by
  have hc : Converges ν (fun N => fluctTriple (box N) x y z e)
      (fun σ => residual ν x y e σ * spinValue σ z) := Converges.mul (fluct_converges ν x y e) (spin_exact z)
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩ | hp
  · apply Converges.unresolved hc
    exact fun N σ => (fluctTriple_four _ _ _ _ _ σ).trans
      (u.centered_one.trans (u.odd_one ((by norm_num : (0 : ℝ) ≤ 4).trans u.centered_one)))
  have hut := u.mono_radius hp.transfer
  have hz := hp.z_inside
  rw [shell_eq (hp.large.trans hut)]
  apply Converges.exterior hc
  filter_upwards [eventually_subset_box (translate x (box T))] with N hn
  exact ⟨fluctTriple_local (hp.large.trans hut) (hp.y_inside.trans hut) (by omega) he,
    u.centered hp hn he⟩

theorem raw_bound (hp : (t = 1 ∧ s = 1 ∧ U = 1 ∧ T = 1) ∨ RawRule u.b x y z t s U T)
    (he : latticeRadius e ≤ 2) :
    Exterior ν x (shell T) (fun σ => product x y e σ * spinValue σ z)
      (u.C * Real.sqrt (density ν T / density ν U) *
        (u.A * Real.sqrt (density ν t) / (t : ℝ) * (u.A * Real.sqrt (density ν s)) *
          (u.A * Real.sqrt (density ν s)))) := by
  have hc : Converges ν (fun N => rawTriple (box N) x y z e)
      (fun σ => product x y e σ * spinValue σ z) := ((product_exact x y e).mul (spin_exact z)).limit ν
  rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | hp
  · apply Converges.unresolved hc
    exact fun N σ => (rawTriple_two _ _ _ _ _ σ).trans
      (u.raw_one.trans (u.odd_one ((by norm_num : (0 : ℝ) ≤ 2).trans u.raw_one)))
  have hut := u.mono_radius hp.transfer
  have hy := hp.y_inside
  have hz := hp.z_inside
  rw [shell_eq (hp.large.trans hut)]
  apply Converges.exterior hc
  filter_upwards [eventually_subset_box (translate x (box T))] with N hn
  exact ⟨raw_local (hp.large.trans hut) (by omega) (by omega) he, u.raw hp hn he⟩

end Tool
end StressTensor.Affine.Collision
end
