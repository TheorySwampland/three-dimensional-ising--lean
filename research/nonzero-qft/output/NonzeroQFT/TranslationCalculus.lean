module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The contractive calculus of finite translation symbols extends to their closed span. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus

variable {G V B : Type*}

section Linear

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The norm-closed complex span of the translation symbols. -/
abbrev SymbolSpace (s : G → V) : Submodule ℂ V :=
  (Submodule.span ℂ (Set.range s)).topologicalClosure

/-- An individual translation symbol in the closed span. -/
def symbol (s : G → V) (g : G) : SymbolSpace s :=
  ⟨s g, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self g))⟩

@[simp] theorem coe_symbol (s : G → V) (g : G) : (symbol s g : V) = s g := rfl

@[simp] theorem coe_linearCombination (s : G → V) (c : G →₀ ℂ) :
    (Finsupp.linearCombination ℂ (symbol s) c : V) = Finsupp.linearCombination ℂ s c :=
  Finsupp.apply_linearCombination ℂ (SymbolSpace s).subtype (symbol s) c

/-- Finite symbol combinations are dense in the symbol space. -/
theorem denseRange_linearCombination (s : G → V) :
    DenseRange (Finsupp.linearCombination ℂ (symbol s)) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change (SymbolSpace s : Set V) ⊆ closure (Set.range (fun c : G →₀ ℂ =>
    (Finsupp.linearCombination ℂ (symbol s) c : V)))
  simp only [coe_linearCombination, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.topologicalClosure_coe]
  exact Set.Subset.rfl

variable [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- Extend the finite calculus continuously from symbol combinations to the closed span. -/
def extend (s : G → V) (T : G → B) : SymbolSpace s →L[ℂ] B :=
  (Finsupp.linearCombination ℂ T).extendOfNorm (Finsupp.linearCombination ℂ (symbol s))

variable (s : G → V) (T : G → B)
  (h : ∀ c : G →₀ ℂ, ‖Finsupp.linearCombination ℂ T c‖ ≤ ‖Finsupp.linearCombination ℂ s c‖)

include h

omit [CompleteSpace B] in
private theorem extend_bound (c : G →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ T c‖ ≤ 1 * ‖Finsupp.linearCombination ℂ (symbol s) c‖ := by
  simpa only [one_mul, ← Submodule.norm_coe, coe_linearCombination] using h c

/-- The calculus evaluates finite symbol combinations coefficientwise. -/
theorem extend_linearCombination (c : G →₀ ℂ) :
    extend s T (Finsupp.linearCombination ℂ (symbol s) c) = Finsupp.linearCombination ℂ T c :=
  LinearMap.extendOfNorm_eq (denseRange_linearCombination s) ⟨1, extend_bound s T h⟩ c

@[simp] theorem extend_symbol (g : G) : extend s T (symbol s g) = T g := by
  simpa only [Finsupp.linearCombination_single, one_smul] using
    extend_linearCombination s T h (Finsupp.single g 1)

theorem norm_extend_le_one : ‖extend s T‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_linearCombination s) zero_le_one (extend_bound s T h)

end Linear

section Multiplication

variable [Add G]

private def convolution (c d : G →₀ ℂ) : G →₀ ℂ :=
  (AddMonoidAlgebra.ofCoeff c * AddMonoidAlgebra.ofCoeff d).coeff

private theorem linearCombination_convolution {A : Type*} [Ring A] [Algebra ℂ A]
    (s : G → A) (hs : ∀ g h, s (g + h) = s g * s h) (c d : G →₀ ℂ) :
    Finsupp.linearCombination ℂ s (convolution c d) =
      Finsupp.linearCombination ℂ s c * Finsupp.linearCombination ℂ s d := by
  let f : Multiplicative G →ₙ* A := ⟨fun g => s g.toAdd, hs⟩
  let F := AddMonoidAlgebra.liftMagma ℂ f
  have hF (a : AddMonoidAlgebra ℂ G) :
      F a = Finsupp.linearCombination ℂ s a.coeff := rfl
  simpa only [hF, convolution, AddMonoidAlgebra.coeff_ofCoeff] using
    map_mul F (AddMonoidAlgebra.ofCoeff c) (AddMonoidAlgebra.ofCoeff d)

variable [NormedRing V] [NormedAlgebra ℂ V]

theorem mul_mem_symbolSpace (s : G → V) (hs : ∀ g h, s (g + h) = s g * s h)
    (x y : SymbolSpace s) : (x : V) * (y : V) ∈ SymbolSpace s := by
  refine (denseRange_linearCombination s).induction_on₂ ?_ ?_ x y
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd))
  · intro c d
    simp only [coe_linearCombination, ← linearCombination_convolution s hs]
    exact coe_linearCombination s (convolution c d) ▸
      (Finsupp.linearCombination ℂ (symbol s) (convolution c d)).property

/-- The product of two elements of the closed symbol span. -/
def symbolMul (s : G → V) (hs : ∀ g h, s (g + h) = s g * s h) (x y : SymbolSpace s) :
    SymbolSpace s :=
  ⟨(x : V) * (y : V), mul_mem_symbolSpace s hs x y⟩

@[simp] theorem coe_symbolMul (s : G → V) (hs : ∀ g h, s (g + h) = s g * s h)
    (x y : SymbolSpace s) : (symbolMul s hs x y : V) = (x : V) * (y : V) := rfl

variable [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The continuous calculus preserves multiplication on the closed symbol span. -/
theorem extend_mul (s : G → V) (T : G → B)
    (h : ∀ c : G →₀ ℂ, ‖Finsupp.linearCombination ℂ T c‖ ≤ ‖Finsupp.linearCombination ℂ s c‖)
    (hs : ∀ g h, s (g + h) = s g * s h) (hT : ∀ g h, T (g + h) = T g * T h)
    (x y : SymbolSpace s) :
    extend s T (symbolMul s hs x y) = extend s T x * extend s T y := by
  refine (denseRange_linearCombination s).induction_on₂ ?_ ?_ x y
  · have hm : Continuous (fun p : SymbolSpace s × SymbolSpace s => symbolMul s hs p.1 p.2) :=
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
    exact isClosed_eq ((extend s T).continuous.comp hm)
      (((extend s T).continuous.comp continuous_fst).mul
        ((extend s T).continuous.comp continuous_snd))
  · intro c d
    have hm : symbolMul s hs (Finsupp.linearCombination ℂ (symbol s) c)
        (Finsupp.linearCombination ℂ (symbol s) d) =
        Finsupp.linearCombination ℂ (symbol s) (convolution c d) := by
      apply Subtype.ext
      simp only [coe_symbolMul, coe_linearCombination, linearCombination_convolution s hs]
    rw [hm, extend_linearCombination s T h, linearCombination_convolution T hT,
      extend_linearCombination s T h, extend_linearCombination s T h]

end Multiplication

end ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus
