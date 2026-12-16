module

public import UniqueCFT.Entropy.Transfer.Dependent
public import UniqueCFT.Entropy.Transfer.Observation
public import UniqueCFT.Lattice.Strip.Window.Likelihood
import UniqueCFT.Entropy.Transfer.Identification
import Mathlib.Tactic.Ring

/-!
# Comparing independent and joint sampling of two finite records

On disjoint records all pairs of labels occur as restrictions of a
single spin configuration. The reciprocal bound for the likelihood
therefore gives the norm comparison for arbitrary finite tables.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Density

open Entropy Entropy.Transfer MeasureTheory Likelihood

variable {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B]

private theorem density_lower {T : A → B → ℝ} (hp : ∀ a b, 0 ≤ T a b)
    {C : ℝ} (h : ∀ a b, 1 ≤ C * density T a b) (a : A) (b : B) :
    col T b * row T a ≤ C * T a b := by
  have he := mul_le_mul_of_nonneg_left (h a b)
    (mul_nonneg (col_nonneg hp b) (row_nonneg hp a))
  rw [mul_one] at he
  refine he.trans_eq ?_
  calc
    _ = C * (col T b * (row T a * density T a b)) := by ring
    _ = _ := by rw [col_row_density hp]

variable {ι : Type*} [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure (ι → Bool)} {σ : Ω → ι → Bool}
    (hσ : MeasurePreserving σ μ ν.toMeasure) (s t : Finset ι)

def jointRead : JointDraw μ (pair ν s t) where
  left ω := readPattern s (σ ω)
  right ω := readPattern t (σ ω)
  measurable F := (measurable_test _ _ F).comp hσ.measurable
  integral F := by
    rw [← integral_map hσ.measurable.aemeasurable
      (measurable_test _ _ F).aestronglyMeasurable,hσ.map_eq]
    exact integral_test ν _ _ F

def splitRead : Draw (μ.prod μ) (pair ν s t) where
  left ω := readPattern s (σ ω.1)
  right ω := readPattern t (σ ω.2)
  measurable F := ((independent ν s t).measurable F).comp (hσ.prod hσ).measurable
  integral F := by
    let d := independent ν s t
    let f := fun w => F (d.left w) (d.right w)
    change (∫ z, f (Prod.map σ σ z) ∂μ.prod μ) = _
    rw [← integral_map (hσ.prod hσ).measurable.aemeasurable
      (d.measurable F).aestronglyMeasurable,(hσ.prod hσ).map_eq]
    exact d.integral F

def tableEvaluation {W : Type*} [MeasurableSpace W] {ρ : Measure W}
    (z : W → A × B) (hz : ∀ f : A × B → ℝ, MemLp (fun w => f (z w)) 2 ρ) :
    (A × B → ℝ) →ₗ[ℝ] Lp ℝ 2 ρ where
  toFun f := (hz f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(hz (f+g)).coeFn_toLp,(hz f).coeFn_toLp,(hz g).coeFn_toLp,
      Lp.coeFn_add ((hz f).toLp _) ((hz g).toLp _)] with w h h₁ h₂ h₃
    rw [h,h₃,Pi.add_apply,Pi.add_apply,h₁,h₂]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(hz (c • f)).coeFn_toLp,(hz f).coeFn_toLp,
      Lp.coeFn_smul c ((hz f).toLp _)] with w h h₁ h₂
    rw [h,RingHom.id_apply,h₂,Pi.smul_apply,Pi.smul_apply,h₁]

def jointMap : (Pattern s × Pattern t → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
  tableEvaluation (fun ω => (readPattern s (σ ω),readPattern t (σ ω)))
    (fun f => (jointRead hσ s t).mem (Function.curry f))

def splitMap : (Pattern s × Pattern t → ℝ) →ₗ[ℝ] Lp ℝ 2 (μ.prod μ) :=
  tableEvaluation (fun ω => (readPattern s (σ ω.1),readPattern t (σ ω.2)))
    (fun f => (splitRead hσ s t).mem (Function.curry f))

theorem jointMap_ae (f : Pattern s × Pattern t → ℝ) :
    jointMap hσ s t f =ᵐ[μ] fun ω => f (readPattern s (σ ω),readPattern t (σ ω)) :=
  (jointRead hσ s t).lift_ae (Function.curry f)

theorem splitMap_ae (f : Pattern s × Pattern t → ℝ) :
    splitMap hσ s t f =ᵐ[μ.prod μ] fun ω => f (readPattern s (σ ω.1),readPattern t (σ ω.2)) :=
  (splitRead hσ s t).lift_ae (Function.curry f)

theorem dist_splitMap (hd : Disjoint s t) {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ x, 1 ≤ C * kernel ν s t x) (f g : Pattern s × Pattern t → ℝ) :
    dist (splitMap hσ s t f) (splitMap hσ s t g) ≤ Real.sqrt C *
      dist (jointMap hσ s t f) (jointMap hσ s t g) := by
  have h (a : Pattern s) (b : Pattern t) : 1 ≤ C * density (pair ν s t) a b := by
    let x (i : ι) := if h : i ∈ s then a ⟨i,h⟩ else if h : i ∈ t then b ⟨i,h⟩ else false
    have he : readPattern s x = a := funext fun i => dite_eq_left i.prop
    have he' : readPattern t x = b := by
      funext i
      have hns : i.val ∉ s := fun h => Finset.disjoint_left.mp hd h i.prop
      simp only [readPattern,x,dite_eq_right hns,dite_eq_left i.prop]
    simpa only [kernel,he,he'] using hk x
  let R := splitRead hσ s t
  let D := jointRead hσ s t
  change dist (R.lift (Function.curry f)) (R.lift (Function.curry g)) ≤
    Real.sqrt C * dist (D.lift (Function.curry f)) (D.lift (Function.curry g))
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg),mul_pow,
    Real.sq_sqrt hC,D.dist_sq,R.dist_sq,Finset.sum_comm (s := Finset.univ (α := Pattern s))]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_lower (pair_nonneg ν) h a b) (sq_nonneg _)

end UniqueCFT.StripWindow.Density
end
