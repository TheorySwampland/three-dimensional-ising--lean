module

public import UniqueCFT.Conformal.Pressure.Upper.Real
public import UniqueCFT.Analysis.Modular.Logarithm.Strip
public import UniqueCFT.Conformal.Modular.Inclusion.Strip
public import UniqueCFT.Conformal.Pressure.Cost.Heat

/-! The real overlap of two relative modular orbits extends through
the strip. The complex group parameter is chosen to land exactly on
the imaginary translation axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm UniqueCFT.Modular.Borchers
open Geometry.Wedge Diamond.Domain Complex Filter
open scoped InnerProductSpace ComplexConjugate Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ : H} {U : Flow (Motion H)} {A : TubeAxis H} {s : ℝ}

namespace RelativeOrbit

variable (o : RelativeOrbit M Ω ψ)

/-- The physical projection of the analytic modular vector. -/
def analytic (z : ℂ) : H := o.J (power o.S o.x z)

theorem analytic_real (t : ℝ) : o.analytic t = o.real t := by
  obtain ⟨y,hg,_⟩ := o.graph
  rw [analytic, power_real hg]
  rfl

theorem hol : DifferentiableOn ℂ o.analytic interior := by
  obtain ⟨y,hg,_⟩ := o.graph
  exact o.J.differentiable.comp_differentiableOn (power_analytic hg).1

theorem cont : ContinuousOn o.analytic strip := by
  obtain ⟨y,hg,_⟩ := o.graph
  exact o.J.continuous.comp_continuousOn (power_analytic hg).2

theorem contract {z : ℂ} (hz : z ∈ strip) : ‖o.analytic z‖ ≤ 1 := by
  obtain ⟨y,hg,hy⟩ := o.graph
  exact (o.contraction _).trans ((power_le hg hz).trans (max_le o.norm.le hy))

/-- The reflected bra is holomorphic. -/
theorem bra_hol : DifferentiableOn ℂ (fun z => innerSL ℂ (o.analytic (-conj z))) interior := by
  intro z hz
  have hw : -conj z ∈ interior := by
    simpa only [Set.mem_ofPred_eq, neg_im, conj_im, neg_neg] using! hz
  have hd : DifferentiableAt ℂ (fun w => o.analytic (-w)) (conj z) :=
    (o.hol.differentiableAt (interior_open.mem_nhds hw)).comp _ differentiableAt_id.neg
  have ht : Tendsto (fun v : ℂ => conj v) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_star.tendsto z).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact fun h => hv (star_injective h)
  have he := (innerSL ℂ).continuous.continuousAt.tendsto.comp
    (hd.hasDerivAt.tendsto_slope.comp ht)
  refine (hasDerivAt_iff_tendsto_slope.mpr (he.congr' ?_)).differentiableAt.differentiableWithinAt
  refine .of_forall fun w => ?_
  simp only [Function.comp_apply, slope_def_module, map_smulₛₗ, map_inv₀, map_sub, conj_conj]

theorem bra_cont : ContinuousOn (fun z => innerSL ℂ (o.analytic (-conj z))) strip :=
  (innerSL ℂ).continuous.comp_continuousOn
    (o.cont.comp (continuous_star.neg.continuousOn) (fun _ hz => by
      simpa only [Set.mem_ofPred_eq, neg_im, star_def, conj_im, neg_neg] using! hz))

end RelativeOrbit

omit [CompleteSpace H] in
private theorem axis_family (A : TubeAxis H) (hs : 0 < s) :
    Family (fun z => A.act ((exp z - 1) * s)) strip := by
  have maps (z : ℂ) (hz : z ∈ strip) : 0 ≤ ((exp z - 1) * s).im := by
    rw [mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, sub_im, one_im, sub_zero, exp_im]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)) hs.le
  refine ⟨fun x => ?_, fun x => (A.upper x).cont.comp (by fun_prop :
    ContinuousOn (fun z : ℂ => (exp z - 1) * s) strip) maps, fun z hz => A.contract (maps z hz)⟩
  refine (A.upper x).hol.comp (by fun_prop :
    DifferentiableOn ℂ (fun z : ℂ => (exp z - 1) * s) interior) fun z hz => ?_
  change 0 < ((exp z - 1) * s).im
  rw [mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, sub_im, one_im, sub_zero, exp_im]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)) hs

variable {m : RelativeOrbit M Ω ψ} {m' : RelativeOrbit M.commutant Ω ψ}
    {n : RelativeOrbit N Ω ψ} {n' : RelativeOrbit N.commutant Ω ψ}

/-- The crossing equation in the interior of the full strip. -/
theorem Crosses.analytic (h : Crosses U s m m' n n')
    (hu : ∀ t : ℝ, ∀ x, A.act t x = U t x) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ interior) :
    ⟪m.analytic (-conj z), n'.analytic z⟫_ℂ =
      ⟪m'.analytic (-conj z), A.act ((exp z - 1) * s) (n.analytic z)⟫_ℂ := by
  have hc := axis_family A hs
  refine UniqueCFT.Modular.Inclusion.strip_unique_interior (m.bra_hol.clm_apply n'.hol)
    (m.bra_cont.clm_apply n'.cont)
    (m'.bra_hol.clm_apply (hc.differentiable_apply (interior_le.trans punctured_le) n.hol))
    (m'.bra_cont.clm_apply (hc.continuous_apply n.cont)) ?_ hz
  intro t
  change ⟪m.analytic (-conj (t : ℂ)), n'.analytic t⟫_ℂ =
    ⟪m'.analytic (-conj (t : ℂ)), A.act ((exp t - 1) * s) (n.analytic t)⟫_ℂ
  rw [conj_ofReal, ← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ← ofReal_mul,
    hu, m.analytic_real, m'.analytic_real, n.analytic_real, n'.analytic_real]
  exact h t

end UniqueCFT.Entropy.Pressure
end
