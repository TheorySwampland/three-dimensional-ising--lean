module

public import UniqueCFT.Analysis.Signed.Definition
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.NormNum

/-!
# Continuity of the two-point determinant in L²

Real inner products give the mixed moments. The first absolute moment
is pairing the lattice absolute value with the constant one vector.
This formulation permits arbitrary coupled realizations of the two laws.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integral_product (u v : Lp ℝ 2 P) :
    (∫ x, u x * v x ∂P) = ⟪u, v⟫ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [Real.inner_apply])

variable [IsFiniteMeasure P]

theorem integral_vector (u : Lp ℝ 2 P) :
    (∫ x, u x ∂P) = ⟪u, Lp.const 2 P (1 : ℝ)⟫ := by
  rw [← integral_product]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with x hx
  simp only [hx, Function.const_apply, mul_one]

theorem size_vector (u : Lp ℝ 2 P) : size P u = ⟪|u|, Lp.const 2 P (1 : ℝ)⟫ := by
  rw [← integral_vector]
  exact integral_congr_ae (Lp.coeFn_abs u).symm

theorem continuous_size : Continuous (fun u : Lp ℝ 2 P => size P u) := by
  simp_rw [size_vector]
  have ha : Continuous (fun v : Lp ℝ 2 P => |v|) :=
    continuous_id.sup continuous_id.neg
  exact ha.inner continuous_const

theorem continuous_cov : Continuous (fun z : Lp ℝ 2 P × Lp ℝ 2 P => cov P z.1 z.2) := by
  simp only [cov, integral_product, integral_vector]
  exact (continuous_fst.inner continuous_snd).sub
    ((continuous_fst.inner continuous_const).mul (continuous_snd.inner continuous_const))

variable {F G H J : Lp ℝ 2 P} {f g h j : ℕ → Lp ℝ 2 P} {C D : ℝ}

theorem pair_of_tendsto (hf : Tendsto f atTop (𝓝 F)) (hh : Tendsto h atTop (𝓝 H))
    (hb : ∀ᶠ k in atTop, Pair P C (f k) (h k)) : Pair P C F H :=
  le_of_tendsto_of_tendsto ((continuous_cov.tendsto _).comp (hf.prodMk_nhds hh)).abs
    ((((continuous_size.tendsto _).comp hf).const_mul C).mul ((continuous_size.tendsto _).comp hh)) hb

theorem minor_of_tendsto (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hh : Tendsto h atTop (𝓝 H)) (hj : Tendsto j atTop (𝓝 J))
    (hb : ∀ᶠ k in atTop, Minor P D (f k) (g k) (h k) (j k)) : Minor P D F G H J := by
  have h₁ := (continuous_cov.tendsto _).comp (hf.prodMk_nhds hh)
  have h₂ := (continuous_cov.tendsto _).comp (hg.prodMk_nhds hj)
  have h₃ := (continuous_cov.tendsto _).comp (hf.prodMk_nhds hj)
  have h₄ := (continuous_cov.tendsto _).comp (hg.prodMk_nhds hh)
  have hi := ((continuous_size.tendsto _).comp hf).const_mul D
  have hk := (hi.mul ((continuous_size.tendsto _).comp hg)).mul ((continuous_size.tendsto _).comp hh)
  exact le_of_tendsto_of_tendsto ((h₁.mul h₂).sub (h₃.mul h₄)).abs
    (hk.mul ((continuous_size.tendsto _).comp hj)) hb

end UniqueCFT.Signed

end
