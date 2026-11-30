module

public import NonzeroQFT.MirrorSignedGeometry
public import NonzeroQFT.MirrorPolynomial

/-! Reflection positivity on smeared fields, with the mirror and the support condition
specified in physical coordinates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory Filter

/-- Complex polynomials in real Schwartz smearings on a positive half-space have a
real, nonnegative reflected expectation. Each summand can have its own degree. -/
def HasPolynomialMirrorPositivity (μ : FieldLaw) (level : Point 2 → ℝ) (reflect : Point 2 → Point 2) :
    Prop :=
  ∀ {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f g : (i : Fin k) → Fin (n i) → RealTest),
    (∀ i j x, level x ≤ 0 → f i j x = 0) → (∀ i j x, g i j x = f i j (reflect x)) →
    let q := mirrorPolynomialPair μ c f g
    q.im = 0 ∧ 0 ≤ q.re

/-- A native lattice mirror acting on physical positions at every positive mesh. -/
structure FieldMirror extends LatticeMirror where
  level : Point 2 → ℝ
  continuous_level : Continuous level
  reflect : Point 2 ≃L[ℝ] Point 2
  level_grid : ∀ a z, level (latticePoint a z) = a * (height z : ℝ)
  reflect_grid : ∀ a z, reflect (latticePoint a z) = latticePoint a (site z)

/-- Pull a real Schwartz test back through the physical reflection. -/
def FieldMirror.reflectTest (m : FieldMirror) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ m.reflect

@[simp] theorem FieldMirror.reflectTest_apply (m : FieldMirror) (f : RealTest) (x : Point 2) :
    m.reflectTest f x = f (m.reflect x) := rfl

/-- The complex polynomial paired with its canonical reflected test family has
nonnegative real pairing, with no independently supplied reflected probes. -/
theorem HasPolynomialMirrorPositivity.reflected (m : FieldMirror) {μ : FieldLaw}
    (hμ : HasPolynomialMirrorPositivity μ m.level m.reflect)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0) :
    let q := mirrorPolynomialPair μ c f (fun i j => m.reflectTest (f i j))
    q.im = 0 ∧ 0 ≤ q.re :=
  hμ c f _ hf (fun _ _ _ => rfl)

/-- Reflection through the physical coordinate plane `x i = 0`. -/
def coordinateFieldMirror (i : Fin 3) : FieldMirror where
  toLatticeMirror := coordinateMirror i
  level x := x i
  continuous_level := continuous_apply i
  reflect := ContinuousLinearEquiv.piCongrRight fun j : Fin 3 =>
    if j = i then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ
  level_grid _ _ := rfl
  reflect_grid a z := by
    ext j
    by_cases hj : j = i <;> simp [coordinateMirror, reflectSite, latticePoint, hj]

/-- Reflection through the physical diagonal plane `x i = x j`, with positive side `x i > x j`. -/
def diagonalFieldMirror (i j : Fin 3) (hij : i ≠ j) : FieldMirror where
  toLatticeMirror := diagonalMirror i j hij
  level x := x i - x j
  continuous_level := (continuous_apply i).sub (continuous_apply j)
  reflect := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 3 => ℝ) (Equiv.swap i j)).symm
  level_grid a z := by simp [latticePoint, diagonalMirror, mul_sub]
  reflect_grid _ _ := rfl

/-- Reflection through the second diagonal family `x i = -x j`. -/
def negativeDiagonalFieldMirror (i j : Fin 3) (hij : i ≠ j) : FieldMirror where
  toLatticeMirror := negativeDiagonalMirror i j hij
  level x := x i + x j
  continuous_level := (continuous_apply i).add (continuous_apply j)
  reflect := (coordinateFieldMirror j).reflect.trans <|
    (diagonalFieldMirror i j hij).reflect.trans (coordinateFieldMirror j).reflect
  level_grid a z := by simp [latticePoint, negativeDiagonalMirror, mul_add]
  reflect_grid a z := by
    simp only [ContinuousLinearEquiv.trans_apply, FieldMirror.reflect_grid]
    rfl

/-- Reverse the choice of positive side, keeping the underlying reflection. -/
def FieldMirror.opposite (m : FieldMirror) : FieldMirror where
  site := m.site
  height z := -m.height z
  level x := -m.level x
  continuous_level := m.continuous_level.neg
  reflect := m.reflect
  invol := m.invol
  height_site z := by simp only [m.height_site]
  fixed z hz := m.fixed z (neg_eq_zero.mp hz)
  mem_box := m.mem_box
  edge x j := by
    rcases m.edge x j with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨neg_nonpos.mpr hx, neg_nonpos.mpr hy⟩
    · exact Or.inl ⟨neg_nonneg.mpr hx, neg_nonneg.mpr hy⟩
  weight_invariant := m.weight_invariant
  level_grid a z := by simp [m.level_grid]
  reflect_grid := m.reflect_grid

private theorem FieldMirror.halfspace_eval {m : FieldMirror} {a : ℝ} (ha : 0 < a)
    {f : RealTest} (hf : ∀ x, m.level x ≤ 0 → f x = 0) (z : Site) (hz : m.height z ≤ 0) :
    f (latticePoint a z) = 0 := by
  apply hf
  rw [m.level_grid]
  exact mul_nonpos_of_nonneg_of_nonpos ha.le (by exact_mod_cast hz)

/-- Every positive cutoff obeys polynomial reflection positivity in physical coordinates. -/
theorem FieldMirror.cutoff_polynomialPositivity (m : FieldMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) :
    HasPolynomialMirrorPositivity (probeFieldLaw ν p a) m.level m.reflect := by
  intro k n c f g hf hg
  exact LatticeMirror.cutoff_mirrorPolynomialPair_nonnegative (hν.mirrorSpinReflectionPositive m.toLatticeMirror)
    p ha c f g (fun i j => m.halfspace_eval ha (hf i j))
    (fun i j z => (hg i j _).trans (congrArg (f i j) (m.reflect_grid a z)))

/-- Every mixed-moment limit of free positive-mesh cutoffs inherits the full polynomial
inequality for this mirror and its specified physical half-space. -/
theorem FieldMirror.tangent_polynomialPositivity (m : FieldMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : ∀ j, 0 < a j)
    (hm : ProbeMomentsConverge ν p a μ) :
    HasPolynomialMirrorPositivity μ m.level m.reflect := by
  intro k n c f g hf hg
  refine LatticeMirror.tangent_mirrorPolynomialPair_nonnegative
    (hν.mirrorSpinReflectionPositive m.toLatticeMirror) hm c f g (Eventually.of_forall fun t => ?_)
  exact ⟨ha t, fun i j => m.halfspace_eval (ha t) (hf i j),
    fun i j z => (hg i j _).trans (congrArg (f i j) (m.reflect_grid _ z))⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
