module

public import UniqueCFT.Conformal.Sector.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From a modular ratio identity to a four-corner scalar relation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

open Complex

theorem Regular.pair (hm : Regular Ω ξ M) (hn : Regular Ω ξ N) :
    Tendsto (fun s : ℝ => (⟪boostAt Ω M (Real.exp s) ξ,
      boostAt Ω N (Real.exp s) ξ⟫_ℂ).im / s)
      (𝓝[>] 0) (𝓝 (value Ω ξ N - value Ω ξ M)) := by
  have hh := (hn.im_slope.sub hm.im_slope).add (hm.cross hn)
  rw [add_zero] at hh
  apply hh.congr
  intro s
  have he : (⟪boostAt Ω M (Real.exp s) ξ,ξ⟫_ℂ).im =
      -(⟪ξ,boostAt Ω M (Real.exp s) ξ⟫_ℂ).im := by
    rw [← conj_im,inner_conj_symm]
  have hx : (⟪ξ,ξ⟫_ℂ).im = 0 := by simp [inner_self_eq_norm_sq_to_K,sq]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,sub_im,sub_im,sub_im,he,hx]
  ring

theorem Regular.four (hm : Regular Ω ξ M) (hn : Regular Ω ξ N)
    (hp : Regular Ω ξ P) (hq : Regular Ω ξ Q)
    (he : ∀ r : ℝ, 0 < r → boostAt Ω M r * boostAt Ω N r⁻¹ =
      boostAt Ω P r * boostAt Ω Q r⁻¹) :
    value Ω ξ M + value Ω ξ Q = value Ω ξ P + value Ω ξ N := by
  have hi (s : ℝ) : ⟪boostAt Ω M (Real.exp s) ξ,boostAt Ω N (Real.exp s) ξ⟫_ℂ =
      ⟪boostAt Ω P (Real.exp s) ξ,boostAt Ω Q (Real.exp s) ξ⟫_ℂ := by
    have hh := he _ (Real.exp_pos (-s))
    rw [← Real.exp_neg,neg_neg,boostAt_eq hm.standardAt,boostAt_eq hp.standardAt,
      Real.log_exp,unitary_neg,unitary_neg] at hh
    rw [boostAt_eq hm.standardAt,boostAt_eq hp.standardAt,Real.log_exp]
    rw [← ((unitary (standard hm.standardAt.1 hm.standardAt.2) s).symm.inner_map_map),
        ← ((unitary (standard hp.standardAt.1 hp.standardAt.2) s).symm.inner_map_map
          (unitary _ s ξ) (boostAt Ω Q (Real.exp s) ξ)),
        LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    exact congrArg (fun V : Motion H => ⟪ξ,V ξ⟫_ℂ) hh
  have hval := tendsto_nhds_unique_of_eventuallyEq (hm.pair hn) (hp.pair hq)
    (Eventually.of_forall fun s => congrArg (fun z : ℂ => z.im / s) (hi s))
  linarith only [hval]

end UniqueCFT.Entropy.Sector
end
