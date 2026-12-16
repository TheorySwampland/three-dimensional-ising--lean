module

public import UniqueCFT.Analysis.Rigidity.Profile.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a coarse node the displacement estimate is unnecessary.
Summing just the rescaling error gives arbitrary inverse powers of the
actual lattice separation, uniformly over all meshes and locations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Set Metric
open scoped Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b Q p : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V}
    {K : ℝ} {z : Grid ι}

theorem scaled_node (hb : 2 ≤ b) (m : ℕ) (δ : Gap ι) (z : Grid ι) :
    δ.val (realPoint ((b^m) • z)) = δ.val (realPoint z)*(b:ℝ)^m ∧
      extent ((b^m) • z) ≤ extent z*(b:ℝ)^m := by
  have he : realPoint ((b^m) • z) = (b:ℝ)^m • realPoint z := by
    rw [realPoint_smul,Nat.cast_pow]
  exact ⟨by rw [he,δ.scale _ (pow_pos (base_pos hb) _),mul_comm],
    extent_of_scale (one_le_pow₀ (base_one hb).le) _ he⟩

omit [Fintype ι] in
theorem site_separated (hb : 2 ≤ b) (hz : 1 ≤ δ.val (realPoint z)) (n : ℕ) :
    site b n z ∈ δ.region := by
  have hh := zero_lt_one.trans_le hz
  rw [realPoint_site hb n z,δ.scale _ (pow_pos (base_pos hb) _)] at hh
  exact pos_of_mul_pos_right hh (pow_nonneg (base_pos hb).le _)

theorem reverse_step (hb : 2 ≤ b) (hz : 1 ≤ δ.val (realPoint z))
    (hK : 0 ≤ K) (h : ∀ y, 1 ≤ δ.val (realPoint y) →
      ‖drift b C f y‖ ≤ K*(extent y)^Q/(δ.val (realPoint y))^p)
    (n m : ℕ) :
    let D := ‖C.symm.toContinuousLinearMap‖
    dist (normalized C f (n+m) ((b^m) • z))
      (normalized C f (n+(m+1)) ((b^(m+1)) • z)) ≤
      D^(n+1)*K*extent z^Q/(δ.val (realPoint z))^p * (D*(b:ℝ)^Q/(b:ℝ)^p)^m := by
  let D := ‖C.symm.toContinuousLinearMap‖
  have hd : 0 ≤ D := norm_nonneg _
  have hp : 1 ≤ (b:ℝ)^m := one_le_pow₀ (base_one hb).le
  obtain ⟨h₁,h₂⟩ := scaled_node hb m δ z
  have hy := h ((b^m) • z) (by rw [h₁]; exact one_le_mul_of_one_le_of_one_le hz hp)
  rw [h₁] at hy
  have h₃ := zero_lt_one.trans_le hz
  have h₄ := zero_lt_one.trans_le hp
  have he := hy.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (extent_pos _).le h₂ _) hK) (pow_nonneg (mul_pos h₃ h₄).le _))
  dsimp only
  rw [dist_comm,dist_eq_norm,←Nat.add_assoc,pow_succ' b m,mul_smul]
  change ‖error b (normalized C f) (n+m) ((b^m) • z)‖ ≤ _
  rw [normalized_error]
  refine ((norm_power _ _ _).trans (mul_le_mul_of_nonneg_left he
    (pow_nonneg hd _))).trans_eq ?_
  rw [show n + m + 1 = n + 1 + m by omega,pow_add]
  exact regroup (D^(n+1)) D K (extent z) (δ.val (realPoint z)) b Q p m

namespace Scheme

variable [DecidableEq ι] [CompleteSpace V] (h : Scheme b δ C f)
include h

theorem reverse (hz : 1 ≤ δ.val (realPoint z)) (hK : 0 ≤ K)
    (hc : ∀ y, 1 ≤ δ.val (realPoint y) →
      ‖drift b C f y‖ ≤ K*(extent y)^Q/(δ.val (realPoint y))^p)
    (hp : ‖C.symm.toContinuousLinearMap‖*(b:ℝ)^Q/(b:ℝ)^p ≤ 1/2) (n : ℕ) :
    dist (normalized C f n z) (kernel b C f (site b n z)) ≤
      2*(‖C.symm.toContinuousLinearMap‖^(n+1)*K*extent z^Q/(δ.val (realPoint z))^p) := by
  let V₀ := ‖C.symm.toContinuousLinearMap‖^(n+1)*K*extent z^Q/(δ.val (realPoint z))^p
  let u (m : ℕ) := normalized C f (n+m) ((b^m) • z)
  have hu : Tendsto u atTop (𝓝 (kernel b C f (site b n z))) := by
    have hl : Tendsto (fun m : ℕ => n+m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
    refine ((h.limit (site_separated h.base hz n)).comp hl).congr fun m => ?_
    rw [Function.comp_apply,cell_refine h.base]
  have hv : 0 ≤ V₀ := by
    have := extent_pos z
    have := zero_lt_one.trans_le hz
    unfold V₀
    positivity
  have hs (m : ℕ) : dist (u m) (u (m+1)) ≤ V₀*(1/2)^m :=
    (reverse_step h.base hz hK hc n m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hp m) hv)
  have hh := dist_le_of_le_geometric_of_tendsto₀ _ _
    (by norm_num : (1/2:ℝ) < 1) hs hu
  rw [show u 0 = normalized C f n z by simp [u]] at hh
  exact hh.trans_eq (show V₀/(1-1/2) = 2*V₀ by ring)

end Scheme
end UniqueCFT.Rigidity.Profile
end
