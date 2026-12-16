module

public import UniqueCFT.Conformal.FlowWeight
public import UniqueCFT.Geometry.Generator
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The special conformal motion is the integral curve of the Ward vector
field. Evaluating a separated kernel on this curve gives a scalar equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology ContDiff

/-- The special conformal path has precisely the infinitesimal velocity
appearing in the Ward identity. -/
theorem hasDerivAt_specialMap {b x : Point 2} {t : ℝ}
    (h : 0 < specialDenom (t • b) x) :
    HasDerivAt (fun u : ℝ => specialMap (u • b) x)
      (wardVector b (specialMap (t • b) x)) t := by
  have hd := (hasDerivAt_specialDenom h).inv h.ne'
  have hn := (hasDerivAt_const t x).sub
    (((hasDerivAt_id' t).smul_const b).const_smul (sqLength x))
  apply (hd.smul hn).congr_deriv
  rw [wardVector, sqLength_specialMap h]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.inv_apply, Pi.zero_apply, smul_eq_mul,
    specialMap, one_mul]
  field_simp
  ring

/-- The open region on which a separated moment kernel is smooth. -/
theorem isOpen_distinct_config (n : ℕ) :
    IsOpen {x : Config 2 n | Function.Injective x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, y i = y j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have hc : ContinuousAt (fun y : Config 2 n => y i - y j) x :=
    ((continuous_apply i).sub (continuous_apply j)).continuousAt
  have hne : x i ≠ x j := fun e => h (hx e)
  filter_upwards [hc.eventually_ne (sub_ne_zero.mpr hne)] with y hy
  exact fun e => (hy (sub_eq_zero.mpr e)).elim

/-- Differentiating the kernel on a pole-free configuration gives the
negative of the relative rate of its compensating weight. -/
theorem WardIdentity.hasDerivAt_kernel {Δ : ℝ} {K : CorrelationKernel}
    (h : WardIdentity Δ K) {n : ℕ}
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    {x : Config 2 n} (hx : Function.Injective x) {b : Point 2} {t : ℝ}
    (hp : ∀ i, 0 < specialDenom (t • b) (x i)) :
    HasDerivAt (fun u : ℝ => K n (fun i => specialMap (u • b) (x i)))
      (-((2 * Δ * ∑ i, b ⬝ᵥ specialMap (t • b) (x i)) *
        K n (fun i => specialMap (t • b) (x i)))) t := by
  let y := fun u : ℝ => fun i => specialMap (u • b) (x i)
  have hy : Function.Injective (y t) :=
    fun i j he => hx (specialMap_injective (hp i) (hp j) he)
  have hd : HasDerivAt y (fun i => wardVector b (y t i)) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_specialMap (hp i)
  have hk : DifferentiableAt ℝ (K n) (y t) :=
    (hs.differentiableOn (by simp) (y t) hy).differentiableAt
      ((isOpen_distinct_config n).mem_nhds hy)
  exact (hk.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
    (eq_neg_of_add_eq_zero_left (h n (y t) hy b))

end UniqueCFT
end
