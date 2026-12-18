module

public import StressTensor.Cone.Transfer
public import StressTensor.Cone.Nonzero
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The linear term of an arbitrary square-integrable annular reading
vanishes at contact. Clipping is removed by dominated convergence, so a
fourth moment bound for the reading is unnecessary. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Shear
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {r : Realization ν p b μ} {x y : Space μ} {J : TemperedField → ℝ}

theorem sandwich_clip_limit (hs : IsScaleCovariant μ Δ) (t : ℝ) (x : Space μ)
    (hj : MemLp (fun ω => J ω * y.val ω) 2 μ.toMeasure)
    (hm : AEStronglyMeasurable J μ.toMeasure) :
    Tendsto (fun n : ℕ => sandwich hs t x y (fun ω => clip n (J ω)))
      atTop (𝓝 (sandwich hs t x y J)) := by
  let u := move hs t x.val
  have hi : Integrable (fun ω => u ω * (J ω * y.val ω)) μ.toMeasure :=
    (Lp.memLp u).integrable_mul hj
  unfold sandwich
  refine tendsto_integral_of_dominated_convergence _ (fun n => (Lp.aestronglyMeasurable u).mul
    (((continuous_clip n).comp_aestronglyMeasurable hm).mul (Lp.aestronglyMeasurable y.val)))
      hi.abs ?_ ?_
  · intro n
    refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (clip_abs _ (Nat.cast_nonneg n)) (abs_nonneg _)) (abs_nonneg _)
  · refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [clip_eventually (J ω)] with n hn
    rw [hn]

theorem Middle.vanish (hj : Middle r Δ t J) (hJ : MemLp J 2 μ.toMeasure)
    (hl : Exclusion hμ hcf.1) (ht : 0 ≤ t)
    (hx : x ∈ sectionAtThree hμ hcf (chamberCone hμ r Δ)) (hy : Lowest hμ hcf y)
    (hd : Dual (sectionAtThree hμ hcf (chamberCone hμ r Δ)) y) (ho : ⟪x,y⟫ = 0) :
    sandwich hcf.1 t x y J = 0 := by
  apply tendsto_nhds_unique (sandwich_clip_limit hcf.1 t x (lowest_product hy hJ) hj.measurable)
  apply tendsto_const_nhds.congr
  intro n
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hm := (continuous_clip n).comp_aestronglyMeasurable hj.measurable
  have hc : MemLp (fun ω => clip n (J ω)) 2 μ.toMeasure :=
    MemLp.of_bound hm n (.of_forall fun ω => (Real.norm_eq_abs _).le.trans (clip_bound hn _))
  have he : MemLp (fun ω => clip n (J ω)^2) 2 μ.toMeasure := by
    refine MemLp.of_bound (hm.pow 2) ((n:ℝ)^2) (.of_forall fun ω => ?_)
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (clip_bound hn _) _
  exact ((source hμ hcf r).sandwich_zero hl hx hy hd ho ht hc he
    (hj.clip_square hμ hcf ht hn)).symm

end StressTensor.Cone
end
