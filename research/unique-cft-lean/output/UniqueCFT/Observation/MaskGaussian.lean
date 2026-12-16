module

public import UniqueCFT.Observation.MaskSpace
public import UniqueCFT.Observation.GaussianSplit

/-! A switch of two independent Gaussian noises is an involutive
isometry of the pair. The selected noise has the same standard law,
even when the chosen report contains redundant signal coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.StableMask

open MeasureTheory ProbabilityTheory WithLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {V : Submodule ℝ (Lp ℝ 2 μ)} (h : StableMask V S)

/-- Swap the two channels on the invisible region. -/
def switchPair (x : V × V) : V × V :=
  (h.select x.1 x.2, h.select x.2 x.1)

theorem switchPair_twice : Function.Involutive h.switchPair := by
  rintro ⟨f, g⟩
  exact Prod.ext (h.select_twice f g) (h.select_twice g f)

/-- Orthogonality in the Hilbert product norm. -/
def switchIsometry : WithLp 2 (V × V) ≃ₗᵢ[ℝ] WithLp 2 (V × V) where
  toFun x := toLp 2 (h.switchPair x.ofLp)
  invFun x := toLp 2 (h.switchPair x.ofLp)
  left_inv x := congrArg (toLp 2) (h.switchPair_twice x.ofLp)
  right_inv x := congrArg (toLp 2) (h.switchPair_twice x.ofLp)
  map_add' x y := congrArg (toLp 2)
    (Prod.ext (h.select_add x.fst y.fst x.snd y.snd) (h.select_add x.snd y.snd x.fst y.fst))
  map_smul' c x := congrArg (toLp 2)
    (Prod.ext (h.select_smul c x.fst x.snd) (h.select_smul c x.snd x.fst))
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    exact h.select_norm_sq _ _

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Both outputs of the switch are again independent standard Gaussian
vectors. The distribution does not depend on the deterministic mask. -/
theorem measurePreserving_switchPair :
    MeasurePreserving h.switchPair ((stdGaussian V).prod (stdGaussian V))
      ((stdGaussian V).prod (stdGaussian V)) := by
  have ht : MeasurePreserving (MeasurableEquiv.toLp 2 (V × V)).symm
      (stdGaussian (WithLp 2 (V × V))) ((stdGaussian V).prod (stdGaussian V)) :=
    Gaussian.measurePreserving_split (E := WithLp 2 (V × V)) (B := V) (F := V)
      (LinearIsometryEquiv.refl ℝ (WithLp 2 (V × V)))
  exact (Gaussian.measurePreserving_split h.switchIsometry).comp (MeasurePreserving.symm _ ht)

/-- The actual noise in a partially revealed observation. -/
theorem measurePreserving_select :
    MeasurePreserving (fun x : V × V => h.select x.1 x.2)
      ((stdGaussian V).prod (stdGaussian V)) (stdGaussian V) :=
  measurePreserving_fst.comp h.measurePreserving_switchPair

/-- The switch is a measurable change of variables on the underlying
two-noise product space. -/
def switchEquiv : (V × V) ≃ᵐ (V × V) where
  toFun := h.switchPair
  invFun := h.switchPair
  left_inv := h.switchPair_twice
  right_inv := h.switchPair_twice
  measurable_toFun := h.measurePreserving_switchPair.measurable
  measurable_invFun := h.measurePreserving_switchPair.measurable

end UniqueCFT.Observation.StableMask
end
