module

public import StressTensor.Cone.Spherical
public import UniqueCFT.Conformal.Radial.Essential
public import UniqueCFT.Analysis.Signed.Convergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inserting a square of an affine function of an orbit test gives
a positive pairing. At a primal-dual contact the linear term vanishes.
The middle reading is allowed to have either sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT.Radial StressTensor.Shear
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {A : Set (Space μ)} {x y : Space μ} {J : TemperedField → ℝ}

/-- The interior state is on the sphere of radius exp(-t) and the
exterior state is on the unit sphere. -/
def sandwich (hs : IsScaleCovariant μ Δ) (t : ℝ) (x y : Space μ)
    (J : TemperedField → ℝ) : ℝ :=
  ∫ ω, move hs t x.val ω * (J ω * y.val ω) ∂μ.toMeasure

def SupportsSquares (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (A : Set (Space μ)) (t : ℝ) (J : TemperedField → ℝ) : Prop :=
  ∀ u ∈ A, ∀ b : ℝ, ∃ w ∈ A, ∀ v, Lowest hμ hcf v →
    ⟪w,v⟫ = sandwich hcf.1 t u v (fun ω => (b + J ω)^2)

theorem lowest_product (hy : Lowest hμ hcf y) (hJ : MemLp J 2 μ.toMeasure) :
    MemLp (fun ω => J ω * y.val ω) 2 μ.toMeasure := by
  obtain ⟨C,_,hC⟩ := mode_bound hμ hcf.1 3
  refine hJ.of_le_mul (hJ.aestronglyMeasurable.mul (Lp.memLp y.val).aestronglyMeasurable) (c := C*‖y‖) ?_
  filter_upwards [hC _ hy.2] with ω hw
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by rwa [Real.norm_eq_abs]) (norm_nonneg _)

theorem sandwich_continuous (hs : IsScaleCovariant μ Δ) (t : ℝ)
    (he : MemLp (fun ω => J ω * y.val ω) 2 μ.toMeasure) :
    Continuous (fun x => sandwich hs t x y J) := by
  let f := he.toLp _
  have hh (u : Space μ) :
      sandwich hs t u y J = ⟪move hs t u.val,f⟫ := by
    rw [sandwich,← UniqueCFT.Signed.integral_product]
    exact integral_congr_ae ((he.coeFn_toLp).mono fun ω hω => congrArg (_ * ·) hω.symm)
  simp only [hh]
  exact ((move hs t).continuous.comp continuous_subtypeVal).inner continuous_const

theorem sandwich_square (hs : IsScaleCovariant μ Δ) (t b : ℝ)
    (h₁ : MemLp (fun ω => J ω * y.val ω) 2 μ.toMeasure)
    (h₂ : MemLp (fun ω => J ω ^ 2 * y.val ω) 2 μ.toMeasure) :
    sandwich hs t x y (fun ω => (b+J ω)^2) =
      b^2 * ⟪S hs t x,y⟫ + 2*b * sandwich hs t x y J +
        sandwich hs t x y (fun ω => J ω^2) := by
  let X := move hs t x.val
  have hi := Lp.memLp X
  have h0 : Integrable (fun ω => b^2 * (X ω * y.val ω)) μ.toMeasure :=
    (hi.integrable_mul (Lp.memLp y.val)).const_mul (b^2)
  have h1 : Integrable (fun ω => 2*b * (X ω * (J ω * y.val ω))) μ.toMeasure :=
    (hi.integrable_mul h₁).const_mul (2*b)
  have h2 : Integrable (fun ω => X ω * (J ω^2 * y.val ω)) μ.toMeasure := hi.integrable_mul h₂
  rw [S_inner,← UniqueCFT.Signed.integral_product]
  simp only [sandwich]
  rw [← integral_const_mul,← integral_const_mul,← integral_add h0 h1]
  have hu : Integrable (fun ω => b^2 * (X ω * y.val ω) +
      2*b * (X ω * (J ω * y.val ω))) μ.toMeasure := h0.add h1
  rw [← integral_add hu h2]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only [X]
  ring

private theorem linear_term_zero {u v : ℝ}
    (h : ∀ b : ℝ, 0 ≤ 2*b*u + v) : u = 0 := by
  by_contra hu
  have he : 2 * (-(v+1) / (2*u)) * u + v = -1 := by field_simp; ring
  exact (by norm_num : ¬(0:ℝ) ≤ -1) (he ▸ h _)

/-- The strong cubic limit is used only to transfer the dual inequality
to unprojected positive readings. No uniform bounds on their magnetic
degrees or their coefficients are required. -/
theorem Source.sandwich_zero (h : Source hμ hcf A) (hl : Exclusion hμ hcf.1)
    (hx : x ∈ sectionAtThree hμ hcf A) (hy : Lowest hμ hcf y)
    (hd : Dual (sectionAtThree hμ hcf A) y) (ho : ⟪x,y⟫ = 0) (ht : 0 ≤ t)
    (hJ : MemLp J 2 μ.toMeasure) (hJ₂ : MemLp (fun ω => J ω^2) 2 μ.toMeasure)
    (hW : SupportsSquares hμ hcf A t J) :
    sandwich hcf.1 t x y J = 0 := by
  apply linear_term_zero (v := sandwich hcf.1 t x y (fun ω => J ω^2))
  intro b
  have hj : MemLp (fun ω => (b + J ω)^2) 2 μ.toMeasure := by
    have hh := ((memLp_const (μ := μ.toMeasure) (p := 2) (b^2)).add
      (hJ.const_mul (2*b))).add hJ₂
    exact hh.ae_eq (Eventually.of_forall fun ω => by simp only [Pi.add_apply]; ring)
  have hd' := (h.dual hl hy.2).mp hd
  have hp : 0 ≤ sandwich hcf.1 t x y (fun ω => (b+J ω)^2) := by
    obtain ⟨f,hf,hfx⟩ := mem_closure_iff_seq_limit.mp hx.1
    have hc := sandwich_continuous hcf.1 t (y := y) (J := fun ω => (b+J ω)^2)
      (lowest_product hy hj)
    refine ge_of_tendsto ((hc.tendsto x).comp hfx) (Eventually.of_forall fun n => ?_)
    obtain ⟨w,hw,he⟩ := hW (f n) (hf n) b
    exact (hd' w hw).trans_eq (he y hy)
  rw [sandwich_square hcf.1 t b (lowest_product hy hJ) (lowest_product hy hJ₂),
    (show Lowest hμ hcf x from hx.2).2 t ht,real_inner_smul_left x y _,ho,mul_zero,mul_zero,
    zero_add] at hp
  exact hp

end StressTensor.Cone
end
