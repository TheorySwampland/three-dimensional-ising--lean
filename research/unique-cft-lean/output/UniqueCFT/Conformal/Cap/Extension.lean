module

public import UniqueCFT.Conformal.Cap.GapRatio
public import UniqueCFT.Analysis.Modular.Logarithm.Domain
import Mathlib.Tactic.FieldSimp

/-! A single large truncated cone and the wedge determine the full
parabolic group on the common strong domain. No common-domain claim
for smaller cones is needed as input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N : VonNeumannAlgebra H} {G : Ground H} (K : Kinematics G)
    {f : Profile} {a t r : ℝ}

open UniqueCFT.Modular.Logarithm

private theorem varying_motion (S : StandardSubspace H) {g : ℝ → ℝ} {v : ℝ → H}
    (hg : ContinuousAt g 0) (hg₀ : g 0 = 0) (hv : DifferentiableAt ℝ v 0)
    (hm : DifferentiableAt ℝ (fun s => motion S (g s) (v 0)) 0) :
    DifferentiableAt ℝ (fun s => motion S (g s) (v s)) 0 := by
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hg₀] using hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hx := ((motion_joint S).tendsto _).comp (ht.prodMk_nhds hv.hasDerivAt.tendsto_slope_zero)
  refine (hasDerivAt_iff_tendsto_slope_zero.mpr
    ((hx.add hm.hasDerivAt.tendsto_slope_zero).congr' ?_)).differentiableAt
  exact .of_forall fun t => by
    simp only [Function.comp_apply,zero_add, ← Complex.coe_smul, map_sub, map_smul, ← smul_add,sub_add_sub_cancel]

theorem regular_of_differentiable (h : StandardAt M Ω)
    (hd : DifferentiableAt ℝ (fun s : ℝ => boostAt Ω M (Real.exp s) ξ) 0) :
    Regular Ω ξ M := by
  simp only [boostAt_eq h,Real.log_exp] at hd
  exact ⟨h,integrable_gap_of_derivative (S := standard h.1 h.2) hd.hasDerivAt⟩

theorem cap_ratio_zero (ha : 0 < a) (hr : 0 < r) :
    boostAt G.vacuum (G.net.cut (quad a)) r =
      K.system.cone (a * (1-r)) * boostAt G.vacuum (G.net.cut 0) r :=
  (K.system.cone_path ha).ratio hr

variable {c : ℝ}

include K in
theorem differentiable_cut (ha : 0 < a)
    (hw : DifferentiableAt ℝ (fun s : ℝ => boostAt G.vacuum (G.net.cut 0) (Real.exp s) ξ) 0)
    (hc : DifferentiableAt ℝ (fun s : ℝ => boostAt G.vacuum (G.net.cut (quad a))
      (Real.exp s) ξ) 0) (hc' : 0 < c) :
    DifferentiableAt ℝ (fun s : ℝ => boostAt G.vacuum (G.net.cut (quad c))
      (Real.exp s) ξ) 0 := by
  let f (s : ℝ) := 1 + c/a * (Real.exp s - 1)
  let g (s : ℝ) := Real.log (f s)
  have hf : f 0 = 1 := by simp [f]
  have hg : g 0 = 0 := by simp [g,hf]
  have hd : DifferentiableAt ℝ g 0 :=
    (show DifferentiableAt ℝ f 0 by unfold f; fun_prop).log (by rw [hf]; exact one_ne_zero)
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < f s :=
    (show ContinuousAt f 0 by unfold f; fun_prop).eventually (lt_mem_nhds (by rw [hf]; norm_num))
  let S := standard G.base.1 G.base.2
  have hN := G.standardCut (f := quad a) (Allowed.parabolic ha 0 0)
  let T := standard hN.1 hN.2
  let v (s : ℝ) := motion S (s-g s) ξ
  have hv : DifferentiableAt ℝ v 0 := by
    simp only [boostAt_eq G.base,Real.log_exp] at hw
    exact (show DifferentiableAt ℝ (fun s => unitary S s ξ) (0-g 0) by
      simpa only [hg,sub_zero] using hw).comp 0 ((hasDerivAt_id' (0:ℝ)).differentiableAt.sub hd)
  have h₀ : v 0 = ξ := by unfold v; rw [hg,sub_zero,motion_zero]
  have hm : DifferentiableAt ℝ (fun s => motion T (g s) (v 0)) 0 := by
    rw [h₀]
    simp only [boostAt_eq hN,Real.log_exp] at hc
    exact (show DifferentiableAt ℝ (fun s => unitary T s ξ) (g 0) by rwa [hg]).comp 0 hd
  refine (varying_motion T hd.continuousAt hg hv hm).congr_of_eventuallyEq ?_
  filter_upwards [hp] with s hs
  change boostAt _ _ _ ξ = unitary T (g s) (unitary S (s-g s) ξ)
  have hT : unitary T (g s) = boostAt G.vacuum (G.net.cut (quad a)) (Real.exp (g s)) := by
    rw [boostAt_eq hN,Real.log_exp]
  have he : a * (1 - Real.exp (g s)) = c * (1 - Real.exp s) := by
    rw [show g s = Real.log (f s) from rfl,Real.exp_log hs]
    unfold f
    field_simp
    ring
  rw [hT,cap_ratio_zero K ha (Real.exp_pos _),cap_ratio_zero K hc' (Real.exp_pos _),he]
  simp only [boostAt_eq G.base,Real.log_exp,LinearIsometryEquiv.coe_mul,Function.comp_apply]
  have hj : unitary S (g s) * unitary S (s-g s) = unitary S s := by
    rw [← unitary_add, add_sub_cancel]
  exact congrArg (K.system.cone (c * (1 - Real.exp s))) (congrArg (fun U : Motion H => U ξ) hj.symm)

include K in
theorem regular_cut (ha : 0 < a)
    (hw : DifferentiableAt ℝ (fun s : ℝ => boostAt G.vacuum (G.net.cut 0) (Real.exp s) ξ) 0)
    (hc : DifferentiableAt ℝ (fun s : ℝ => boostAt G.vacuum (G.net.cut (quad a))
      (Real.exp s) ξ) 0) (hc' : 0 < c) :
    Regular G.vacuum ξ (G.net.cut (quad c)) :=
  regular_of_differentiable (G.standardCut (Allowed.parabolic hc' 0 0))
    (differentiable_cut K ha hw hc hc')

end UniqueCFT.Entropy.Sector
end
