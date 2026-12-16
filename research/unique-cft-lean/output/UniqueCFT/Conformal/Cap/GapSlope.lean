module

public import UniqueCFT.Conformal.Cap.GapRatio
import Mathlib.Tactic.FieldSimp

/-! Differentiating the relative modular motion needs only the two
absolute first moments. Reparametrizing each ratio on the positive
half-line gives a single derivative for the cone charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N : VonNeumannAlgebra H} {G : Ground H} (K : Kinematics G)
    {f : Profile} {a t r : ℝ}

theorem boostAt_negative (h : StandardAt M Ω) (s : ℝ) :
    boostAt Ω M (Real.exp (-s)) = (boostAt Ω M (Real.exp s))⁻¹ := by
  rw [boostAt_eq h,boostAt_eq h,Real.log_exp,Real.log_exp,unitary_neg]

theorem Regular.relative_pair (h : Regular Ω ξ N) (k : Regular Ω ξ M) (s : ℝ)
    (A : Motion H)
    (he : boostAt Ω N (Real.exp (-s)) = A * boostAt Ω M (Real.exp (-s))) :
    ⟪boostAt Ω N (Real.exp s) ξ,boostAt Ω M (Real.exp s) ξ⟫_ℂ = ⟪ξ,A ξ⟫_ℂ := by
  rw [← (boostAt Ω N (Real.exp (-s))).inner_map_map, boostAt_negative h.standardAt,
    show (boostAt Ω N (Real.exp s))⁻¹ (boostAt Ω N (Real.exp s) ξ) = ξ from
      (boostAt Ω N (Real.exp s)).symm_apply_apply ξ,← boostAt_negative h.standardAt,he,
    boostAt_negative k.standardAt,LinearIsometryEquiv.coe_mul,Function.comp_apply,
    show (boostAt Ω M (Real.exp s))⁻¹ (boostAt Ω M (Real.exp s) ξ) = ξ from
      (boostAt Ω M (Real.exp s)).symm_apply_apply ξ]

private theorem reparametrize {g F : ℝ → ℝ} {t L : ℝ} (ht : 0 < t)
    (hg : HasDerivAt g t 0) (h₀ : g 0 = 0)
    (hf : Tendsto (fun s : ℝ => F s / s) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun u : ℝ => F (g u) / u) (𝓝[>] 0) (𝓝 (t * L)) := by
  have hq : Tendsto (fun u : ℝ => g u / u) (𝓝[>] 0) (𝓝 t) := by
    simpa only [zero_add,h₀,sub_zero,smul_eq_mul,div_eq_inv_mul] using hg.tendsto_slope_zero_right
  have hp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < g u := by
    filter_upwards [hq.eventually (lt_mem_nhds ht),self_mem_nhdsWithin] with u hu hu'
    simpa only [zero_mul] using (lt_div_iff₀ (show 0 < u from hu')).mp hu
  have hs : Tendsto g (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [h₀] using hg.continuousAt.continuousWithinAt.tendsto,hp⟩
  refine (hq.mul (hf.comp hs)).congr' ?_
  filter_upwards [hp] with u hu
  rw [Function.comp_apply,div_mul_div_comm, mul_comm (g u)]
  exact mul_div_mul_right _ _ hu.ne'

abbrev coneSlope (K : Kinematics G) (ξ : H) (u : ℝ) :=
  (⟪ξ,K.system.cone u ξ⟫_ℂ).im / u

theorem gap_slope (b : ℝ) (ht : 0 < t)
    (hw : Regular G.vacuum ξ (G.net.cut (const b)))
    (hc : Regular G.vacuum ξ (G.net.cut (const b + quad t⁻¹))) :
    Tendsto (coneSlope K ξ) (𝓝[>] 0)
      (𝓝 (t * (value G.vacuum ξ (G.net.cut (const b)) -
        value G.vacuum ξ (G.net.cut (const b + quad t⁻¹))))) := by
  let g (u : ℝ) := -Real.log (1-t*u)
  have hg : HasDerivAt g t 0 := by
    simpa [g] using! ((((hasDerivAt_id' (0:ℝ)).const_mul t).const_sub 1).log (by simp)).neg
  have hp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < 1-t*u :=
    ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id' _) :
      ContinuousAt (fun u : ℝ => t*u) 0)).eventually (lt_mem_nhds (by simp : 0 < 1-t*0))).filter_mono
        nhdsWithin_le_nhds
  refine (reparametrize (g := g) ht hg (by simp [g]) (hc.pair hw)).congr' ?_
  filter_upwards [hp] with u hu
  have he : t⁻¹ * (1 - Real.exp (-g u)) = u := by
    rw [show -g u = Real.log (1-t*u) by simp [g],Real.exp_log hu,sub_sub_cancel]
    exact inv_mul_cancel_left₀ ht.ne' u
  have hx := cap_ratio K b (inv_pos.mpr ht) (Real.exp_pos (-g u))
  rw [he] at hx
  rw [hc.relative_pair hw _ _ hx]

theorem reflected_gap_slope (b : ℝ) (ht : 0 < t)
    (hw : Regular G.vacuum ξ (reflectedCut G (const b)))
    (hc : Regular G.vacuum ξ (reflectedCut G (const b + quad t⁻¹))) :
    Tendsto (coneSlope K ξ) (𝓝[>] 0)
      (𝓝 (t * (value G.vacuum ξ (reflectedCut G (const b)) -
        value G.vacuum ξ (reflectedCut G (const b + quad t⁻¹))))) := by
  let g (u : ℝ) := Real.log (1+t*u)
  have hg : HasDerivAt g t 0 := by
    simpa [g] using! (((hasDerivAt_id' (0:ℝ)).const_mul t).const_add 1).log (by simp)
  refine (reparametrize (g := g) ht hg (by simp [g]) (hc.pair hw)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  have he : t⁻¹ * ((Real.exp (-g u))⁻¹ - 1) = u := by
    rw [Real.exp_neg,inv_inv,show g u = Real.log (1+t*u) from rfl,Real.exp_log (by positivity),
      add_sub_cancel_left]
    exact inv_mul_cancel_left₀ ht.ne' u
  have hx := reflected_cap_ratio K b (inv_pos.mpr ht) (Real.exp_pos (-g u))
  rw [he] at hx
  rw [hc.relative_pair hw _ _ hx]

end UniqueCFT.Entropy.Sector
end
