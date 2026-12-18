module

public import UniqueCFT.Observation.GaussianSplit
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Switching two independent white noises on an arbitrary finite mask.
The switch is a Hilbert-space isometry. In a single conditional expectation
over both noises one may instead shift only the visible coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory WithLp UniqueCFT.Observation

variable {I : Type*} [DecidableEq I]
local notation "V" => EuclideanSpace ℝ I

def select (S : Finset I) (x y : V) : V :=
  toLp 2 fun i => if i ∈ S then x i else y i

variable (S : Finset I)

@[simp] theorem select_apply (x y : V) (i : I) :
    select S x y i = if i ∈ S then x i else y i := rfl

theorem select_add (x y z t : V) :
    select S (x + y) (z + t) = select S x z + select S y t := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem select_smul (c : ℝ) (x y : V) :
    select S (c • x) (c • y) = c • select S x y := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem select_twice (x y : V) : select S (select S x y) (select S y x) = x := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

variable [Fintype I]
theorem select_sq (x y : V) :
    ‖select S x y‖ ^ 2 + ‖select S y x‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi, add_comm]

def switchPair (x : V × V) : V × V :=
  (select S x.1 x.2, select S x.2 x.1)

omit [Fintype I] in
theorem switch_twice : Function.Involutive (switchPair S) :=
  fun x => Prod.ext (select_twice S x.1 x.2) (select_twice S x.2 x.1)

def switchIsometry : WithLp 2 (V × V) ≃ₗᵢ[ℝ] WithLp 2 (V × V) where
  toFun x := toLp 2 (switchPair S x.ofLp)
  invFun x := toLp 2 (switchPair S x.ofLp)
  left_inv x := congrArg (toLp 2) (switch_twice S x.ofLp)
  right_inv x := congrArg (toLp 2) (switch_twice S x.ofLp)
  map_add' x y := congrArg (toLp 2)
    (Prod.ext (select_add S x.fst y.fst x.snd y.snd) (select_add S x.snd y.snd x.fst y.fst))
  map_smul' c x := congrArg (toLp 2)
    (Prod.ext (select_smul S c x.fst x.snd) (select_smul S c x.snd x.fst))
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    exact select_sq S _ _

theorem switch_preserving :
    MeasurePreserving (switchPair S) ((stdGaussian V).prod (stdGaussian V))
      ((stdGaussian V).prod (stdGaussian V)) := by
  have ht : MeasurePreserving (MeasurableEquiv.toLp 2 (V × V)).symm
      (stdGaussian (WithLp 2 (V × V))) ((stdGaussian V).prod (stdGaussian V)) :=
    Gaussian.measurePreserving_split (E := WithLp 2 (V × V)) (B := V) (F := V)
      (LinearIsometryEquiv.refl ℝ (WithLp 2 (V × V)))
  exact (Gaussian.measurePreserving_split (switchIsometry S)).comp (MeasurePreserving.symm _ ht)

theorem select_preserving :
    MeasurePreserving (fun w : V × V => select S w.1 w.2)
      ((stdGaussian V).prod (stdGaussian V)) (stdGaussian V) :=
  measurePreserving_fst.comp (switch_preserving S)

omit [Fintype I] in
theorem select_shift (v : V) (w : V × V) :
    select S (w.1 + v) w.2 = select S w.1 w.2 + select S v 0 := by
  rw [← select_add, add_zero]

theorem integral_masked (v : V) (F : V → ℝ) (hf : Measurable F) :
    (∫ w, F (select S (w.1 + v) w.2) ∂(stdGaussian V).prod (stdGaussian V)) =
      ∫ y, F (y + select S v 0) ∂stdGaussian V := by
  simp only [select_shift]
  let f (w : V × V) := select S w.1 w.2
  have hp : MeasurePreserving f ((stdGaussian V).prod (stdGaussian V)) (stdGaussian V) :=
    select_preserving S
  have hg : Measurable (fun y : V => F (y + select S v 0)) :=
    hf.comp (measurable_id.add measurable_const)
  exact ((integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (congrArg (fun μ : Measure V => ∫ y, F (y + select S v 0) ∂μ) hp.map_eq))

end StressTensor.Affine
end
