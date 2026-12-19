module

public import UniqueCFT.Conformal.Radial.Level
public import UniqueCFT.Conformal.Radial.Spectrum
import Mathlib.Tactic.Ring

/-! The first surviving radial level of a vector can be isolated by
positive dilations. Only the components of that vector below the chosen
threshold enter the argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open Filter UniqueCFT.Radial UniqueCFT.CompactBound
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x : Space μ}

include hμ

private theorem active_mem {d L : ℝ} (hd : d ≤ L) (hx : component hcf.1 d x ≠ 0) :
    d ∈ exponents (S hcf.1 1) L := by
  have he := proj_eigen (S hcf.1 1) d x
  have hb := (eigen_bounds hμ hcf hx he).2
  exact ⟨neg_nonpos.mp (Real.exp_le_one_iff.mp hb), hd, _, hx, he⟩

private theorem scaled_at (e : ℝ) (hz : ∀ d, d < e → component hcf.1 d x = 0) :
    Tendsto (fun t : ℝ => exp (e*t) • S hcf.1 t x) atTop (𝓝 (component hcf.1 e x)) := by
  let hf := finite_levels hμ hcf e
  obtain ⟨δ, hδ, hg⟩ := gap (finite_levels hμ hcf) e
  have ht : Tendsto (fun t : ℝ => exp (-(δ*t)) * ‖x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).mul_const ‖x‖
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t hp
  have hr := remainder (S_compact hμ hcf.1 one_pos)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1))
    (fun _ _ hn h => eigen_bounds hμ hcf hn h) hp
    (A := S hcf.1 t) (fun _ _ hm => mode_of_one hμ hcf hm t hp)
    (fun d => hf.mem_toFinset (a := d)) hg x
  rw [Finset.sum_eq_single e] at hr
  · have hb := mul_le_mul_of_nonneg_left hr (exp_pos (e*t)).le
    rw [← Real.norm_of_nonneg (exp_pos (e*t)).le, ← norm_smul, smul_sub, smul_smul,
      ← Real.exp_add, show e*t + -t*e = 0 by ring, Real.exp_zero, one_smul,
      Real.norm_of_nonneg (exp_pos (e*t)).le, ← mul_assoc, ← Real.exp_add,
      show e*t + -t*(e+δ) = -(δ*t) by ring] at hb
    rw [dist_eq_norm]
    exact hb
  · intro d hd hne
    change exp (-t*d) • component hcf.1 d x = 0
    rw [hz d ((hf.mem_toFinset.mp hd).2.1.lt_of_ne hne), smul_zero]
  · intro he
    have hzero : component hcf.1 e x = 0 := by
      by_contra hn
      exact he (hf.mem_toFinset.mpr (active_mem hμ hcf le_rfl hn))
    change exp (-t*e) • component hcf.1 e x = 0
    rw [hzero, smul_zero]

/-- At the cubic threshold the limit also holds if the third level is absent. -/
theorem scaled_limit (hz : ∀ d : ℝ, d < 3 → component hcf.1 d x = 0) :
    Tendsto (fun t : ℝ => exp (3*t) • S hcf.1 t x) atTop (𝓝 (component hcf.1 3 x)) :=
  scaled_at hμ hcf 3 hz

/-- If any lower component survives, a positive rescaling extracts one
such nonzero component as a norm limit. -/
theorem leading_below (hx : ∃ d : ℝ, d < 3 ∧ component hcf.1 d x ≠ 0) :
    ∃ e : ℝ, e < 3 ∧ component hcf.1 e x ≠ 0 ∧
      Tendsto (fun t : ℝ => exp (e*t) • S hcf.1 t x) atTop (𝓝 (component hcf.1 e x)) := by
  have hf : {d : ℝ | d < 3 ∧ component hcf.1 d x ≠ 0}.Finite :=
    (finite_levels hμ hcf 3).subset fun _ hd => active_mem hμ hcf hd.1.le hd.2
  obtain ⟨e, ⟨he, hn⟩, hmin⟩ := hf.isCompact.exists_isLeast hx
  refine ⟨e, he, hn, scaled_at hμ hcf e ?_⟩
  intro d hd
  by_contra hne
  exact hd.not_ge (hmin ⟨hd.trans he, hne⟩)

end StressTensor.IsingIII.RadialSpin.Pseudo
end
