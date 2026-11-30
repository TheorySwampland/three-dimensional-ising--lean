module

public import NonzeroQFT.InsertionOSWord
public import NonzeroQFT.InsertionOSGram
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The positive-time polynomial space of a critical tangent

A polynomial is a finite complex linear combination of words in compactly
supported real probes. The reflected expectations give its inner product after
quotienting by vectors of zero reflected norm. The Hilbert completion contains
these polynomial vectors as a dense subspace.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom
open scoped InnerProductSpace

/-- Properties of the field law used to construct the polynomial OS space and its insertions. -/
structure Datum (μ : FieldLaw) (m : FieldMirror) : Prop where
  positive : HasPolynomialMirrorPositivity μ m.level m.reflect
  integrable : ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure
  stationary : TranslationInvariantMoments μ

/-- Every critical mixed-moment tangent supplies the data at each native mirror. -/
theorem datum_of_tangent (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ}
    {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) : Datum μ m :=
  ⟨m.tangent_polynomialPositivity ν.property ha.1 hm, fun n f => (hm n f).1,
    translationInvariantMoments_of_tangent ν p ha hw hm⟩

variable {μ : FieldLaw} {m : FieldMirror}

/-- The finite polynomial quotient by the radical of reflected expectations. -/
def State (_ : Datum μ m) := (Word m →₀ ℂ) ⧸ radical (kernel μ m)

instance (D : Datum μ m) : AddCommGroup (State D) :=
  inferInstanceAs (AddCommGroup ((Word m →₀ ℂ) ⧸ radical (kernel μ m)))

instance (D : Datum μ m) : Module ℂ (State D) :=
  inferInstanceAs (Module ℂ ((Word m →₀ ℂ) ⧸ radical (kernel μ m)))

theorem gram_nonneg (D : Datum μ m) (P : Word m →₀ ℂ) :
    0 ≤ (gram (kernel μ m) P P).re := by
  rw [gram_eq_sum]
  exact kernel_sum_nonnegative D.positive D.integrable P.support P

@[instance_reducible] def stateCore (D : Datum μ m) : InnerProductSpace.Core ℂ (State D) :=
  quotientCore _ (kernel_star_swap D.positive D.integrable) (gram_nonneg D)

instance (D : Datum μ m) : NormedAddCommGroup (State D) :=
  (stateCore D).toNormedAddCommGroup

instance (D : Datum μ m) : InnerProductSpace ℂ (State D) :=
  letI := stateCore D
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (State D))

/-- The OS vector of a finite polynomial. -/
def polynomial (D : Datum μ m) : (Word m →₀ ℂ) →ₗ[ℂ] State D :=
  (radical (kernel μ m)).mkQ

/-- A word yields its product of field evaluations, with coefficient one. -/
def word (D : Datum μ m) (u : Word m) : State D :=
  polynomial D (Finsupp.single u 1)

theorem inner_polynomial (D : Datum μ m) (P Q : Word m →₀ ℂ) :
    ⟪polynomial D P, polynomial D Q⟫_ℂ = gram (kernel μ m) P Q := rfl

theorem inner_word (D : Datum μ m) (u w : Word m) :
    ⟪word D u, word D w⟫_ℂ = kernel μ m u w := by
  simp only [word, inner_polynomial, gram_single_single, star_one, one_mul]

/-- The Hilbert completion of the actual reflected polynomial space. -/
abbrev Hilbert (D : Datum μ m) := UniformSpace.Completion (State D)

theorem denseRange_polynomial (D : Datum μ m) :
    DenseRange (fun P : Word m →₀ ℂ => (polynomial D P : Hilbert D)) :=
  by
  have hs : Function.Surjective (polynomial D) := (radical (kernel μ m)).mkQ_surjective
  exact (UniformSpace.Completion.denseRange_coe (α := State D)).comp hs.denseRange (by fun_prop)

/-- Multiplication by the midpoint field after the forward translation, descended to
the quotient. The symmetry of the smearing gives preservation of null polynomials. -/
def insertion (D : Datum μ m) {v : Point 2} (hv : IsForwardNormal m v)
    {t : ℝ} (ht : 0 ≤ t) (b : Probe m)
    (hb : shiftProbe (t • v) (m.reflectTest b.val) = b.val) : State D →ₗ[ℂ] State D :=
  quotientAction (kernel μ m) (insertWord hv ht b) (kernel_insertWord D.stationary hv ht b hb)

variable (D : Datum μ m) {v : Point 2} (hv : IsForwardNormal m v)
    {t : ℝ} (ht : 0 ≤ t) (b : Probe m) (hb : shiftProbe (t • v) (m.reflectTest b.val) = b.val)

theorem insertion_polynomial (P : Word m →₀ ℂ) :
    insertion D hv ht b hb (polynomial D P) = polynomial D (action (insertWord hv ht b) P) := rfl

theorem insertion_word (u : Word m) :
    insertion D hv ht b hb (word D u) = word D (insertWord hv ht b u) := by
  simp only [word, insertion_polynomial, action_single]

/-- Reflection and stationarity make the smeared insertion symmetric on finite vectors. -/
theorem insertion_symmetric (P Q : State D) :
    ⟪insertion D hv ht b hb P, Q⟫_ℂ = ⟪P, insertion D hv ht b hb Q⟫_ℂ :=
  quotientAction_symm (kernel μ m) (kernel_star_swap D.positive D.integrable) _
    (kernel_insertWord D.stationary hv ht b hb) P Q

/-- The square identity (A32) for the actual smeared insertion. -/
theorem insertion_norm_sq (P : State D) :
    (‖insertion D hv ht b hb P‖ ^ 2 : ℝ) =
      (⟪P, insertion D hv ht b hb (insertion D hv ht b hb P)⟫_ℂ).re := by
  rw [← insertion_symmetric]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- Applying the `N`th power to any basis word gives the `N` equally spaced insertions
and the original word translated by `N` time steps. -/
theorem insertion_pow_word (N : ℕ) (u : Word m) :
    (insertion D hv ht b hb ^ N) (word D u) =
      word D (((List.range N).map fun j => (shift hv ht)^[j] b) ++ u.map ((shift hv ht)^[N])) := by
  rw [← iterate_insertWord hv ht b N u]
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, insertion_word, Function.iterate_succ_apply']

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
