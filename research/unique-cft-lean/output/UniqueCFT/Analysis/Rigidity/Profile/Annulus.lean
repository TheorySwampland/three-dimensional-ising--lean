module

public import UniqueCFT.Analysis.Rigidity.Profile.Rapid
public import UniqueCFT.Analysis.Rigidity.Profile.Envelope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A decaying scaling operator controls the original two-point table
uniformly over all lattice positions in a fixed radial band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set Filter Metric
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b n : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V} {z : Grid ι}

theorem unscale (C : V ≃L[ℝ] V) (f : Grid ι → V) (n : ℕ) (z : Grid ι) :
    (C.toContinuousLinearMap^n) (normalized C f n z) = f z := by
  induction n with
  | zero => rw [pow_zero,one_apply_eq_self,normalized,pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp]
    change (C.toContinuousLinearMap^n) (C (normalized C f (n+1) z)) = _
    rw [normalized_next,ih]

variable [Fintype ι]

def radial (ι : Type*) [Fintype ι] : Gap ι where
  val x := ‖x‖
  continuous := continuous_norm
  scale _ ht x := norm_smul_of_nonneg ht.le x

theorem radial_stable (ι : Type*) [Fintype ι] : Stable (radial ι) 1 := by
  refine ⟨zero_le_one,fun x y => ?_⟩
  change ‖x‖ ≤ ‖y‖ + _
  rw [one_mul,dist_eq_norm,add_comm]
  exact norm_le_norm_sub_add _ _

variable [DecidableEq ι] [CompleteSpace V]

theorem Scheme.band_bound (h : Scheme b (radial ι) C f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n z, 5 ≤ (b:ℝ)^n → (b:ℝ)^n/2 ≤ ‖realPoint z‖ →
      ‖realPoint z‖ ≤ 4*(b:ℝ)^n → ‖f z‖ ≤ ‖C.toContinuousLinearMap^n‖*K := by
  let S := {x : Point ι | ‖x‖ ∈ Icc (1/2:ℝ) 4}
  have hc : IsCompact S := (isCompact_closedBall (0 : Point ι) 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun x hx => by
      rw [mem_closedBall,dist_zero_right]; exact hx.2)
  have hs : S ⊆ (radial ι).region :=
    fun _ hx => (by norm_num : (0:ℝ) < 1/2).trans_le hx.1
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (h.smooth.continuousOn.mono hs)
  obtain ⟨W,hW,hw⟩ := h.rapid 2 2 0
  refine ⟨W+|M|,by positivity,?_⟩
  intro n z hn hz hu
  let H := (b:ℝ)^n
  have ha : extent z ≤ H^2 := by
    unfold extent H
    nlinarith only [hn,hu]
  have hg : 1 ≤ ‖realPoint z‖ := by linarith only [hn,hz]
  have hd : (b:ℝ)^n ≤ ‖realPoint z‖^2 := by nlinarith only [hn,hz]
  have ht := hw n z ha hg hd
  rw [pow_zero,div_one,dist_eq_norm] at ht
  have hx : site b n z ∈ S := by
    rw [realPoint_site h.base n z,norm_smul_of_nonneg (pow_nonneg (base_pos h.base).le _)]
      at hz hu
    have hp := pow_pos (base_pos h.base) n
    exact ⟨(mul_le_mul_iff_right₀ hp).mp (by linarith only [hz]),
      (mul_le_mul_iff_right₀ hp).mp (by linarith only [hu])⟩
  have hv : ‖normalized C f n z‖ ≤ W+|M| :=
    (norm_le_norm_sub_add _ _).trans (add_le_add ht ((hM _ hx).trans (le_abs_self M)))
  rw [←unscale C f n z]
  exact ((C.toContinuousLinearMap^n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem Scheme.annular (h : Scheme b (radial ι) C f) (m : ℕ)
    (ht : Tendsto (fun n : ℕ => ((b:ℝ)^n)^m * ‖C.toContinuousLinearMap^n‖)
      atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ z : Grid ι, (b:ℝ)^n/2 ≤ ‖realPoint z‖ →
      ‖realPoint z‖ ≤ 4*(b:ℝ)^n → ((b:ℝ)^n)^m * ‖f z‖ ≤ ε := by
  obtain ⟨K,_,hK⟩ := h.band_bound
  intro ε he
  have hu := ht.mul_const K
  rw [zero_mul] at hu
  filter_upwards [hu.eventually_le_const he,
    (tendsto_pow_atTop_atTop_of_one_lt (base_one h.base)).eventually (eventually_ge_atTop 5)]
    with n hn hn' z hz hv
  rw [mul_assoc] at hn
  exact (mul_le_mul_of_nonneg_left (hK n z hn' hz hv) (by positivity)).trans hn

end UniqueCFT.Rigidity.Profile
end
