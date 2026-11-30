module

public import NonzeroQFT.MirrorField

/-! The reflected moment kernel of compactly supported positive-time polynomials. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom MeasureTheory

/-- A compactly supported real probe that vanishes on the nonpositive half-space. -/
def Probe (m : FieldMirror) :=
  {f : RealTest // HasCompactSupport (f : Point 2 → ℝ) ∧
    ∀ x, m.level x ≤ 0 → f x = 0}

/-- The factors in a monomial in positive-time probes. The empty word is the constant one. -/
abbrev Word (m : FieldMirror) := List (Probe m)

/-- The expectation of the reflected left monomial times the right monomial. -/
def kernel (μ : FieldLaw) (m : FieldMirror) (u v : Word m) : ℂ :=
  (mixedMoment μ (Fin.append (fun i => m.reflectTest (u.get i).val)
    (fun j => (v.get j).val)) : ℂ)

/-- Native polynomial reflection positivity makes every finite Gram form real and nonnegative. -/
theorem kernel_gram {μ : FieldLaw} {m : FieldMirror}
    (hRP : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hI : ∀ (n : ℕ) (f : Fin n → RealTest),
      Integrable (fun ω : TemperedField ↦ ∏ i, ω (f i)) μ.toMeasure)
    {ι : Type*} [Fintype ι] (w : ι → Word m) (c : ι → ℂ) :
    let q := ∑ i, ∑ j, star (c i) * c j * kernel μ m (w i) (w j)
    q.im = 0 ∧ 0 ≤ q.re := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f (i : Fin (Fintype.card ι)) (j : Fin (w (e i)).length) : RealTest := ((w (e i)).get j).val
  have h := hRP.reflected m (fun i ↦ c (e i)) f
    (fun i j x hx ↦ ((w (e i)).get j).property.2 x hx)
  dsimp only at h
  rw [mirrorPolynomialPair_eq_sum μ hI] at h
  let term (i j : ι) : ℂ := star (c i) * c j * kernel μ m (w i) (w j)
  change (∑ i, ∑ j, term (e i) (e j)).im = 0 ∧ 0 ≤ (∑ i, ∑ j, term (e i) (e j)).re at h
  have he : (∑ i, ∑ j, term (e i) (e j)) = ∑ i, ∑ j, term i j := by
    simp_rw [e.sum_comp]
    exact e.sum_comp (fun i ↦ ∑ j, term i j)
  simpa only [he] using h

/-- The reflected pairing of a finitely supported coefficient family has nonnegative real part. -/
theorem kernel_sum_nonnegative {μ : FieldLaw} {m : FieldMirror}
    (hRP : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hI : ∀ (n : ℕ) (f : Fin n → RealTest),
      Integrable (fun ω : TemperedField ↦ ∏ i, ω (f i)) μ.toMeasure)
    (s : Finset (Word m)) (c : Word m → ℂ) :
    0 ≤ (∑ u ∈ s, ∑ v ∈ s, star (c u) * c v * kernel μ m u v).re := by
  classical
  let term (u v : Word m) := star (c u) * c v * kernel μ m u v
  have he : (∑ u : s, ∑ v : s, term u v) = ∑ u ∈ s, ∑ v ∈ s, term u v := by
    rw [Finset.sum_coe_sort s (fun u ↦ ∑ v : s, term u v)]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_coe_sort s (term u)
  have h : 0 ≤ (∑ u : s, ∑ v : s, term u v).re :=
    (kernel_gram hRP hI (fun u : s ↦ u.val) (fun u : s ↦ c u.val)).2
  rwa [he] at h

/-- Reality of the two-word Gram form gives the Hermitian symmetry of the kernel. -/
theorem kernel_star_swap {μ : FieldLaw} {m : FieldMirror}
    (hRP : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hI : ∀ (n : ℕ) (f : Fin n → RealTest),
      Integrable (fun ω : TemperedField ↦ ∏ i, ω (f i)) μ.toMeasure)
    (u v : Word m) : star (kernel μ m u v) = kernel μ m v u := by
  have h := (kernel_gram hRP hI (![u, v] : Fin 2 → Word m) (![1, Complex.I] : Fin 2 → ℂ)).1
  simp [Fin.sum_univ_two, kernel, Complex.mul_im] at h
  rw [kernel, kernel, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj]
  simp only [List.get_eq_getElem]
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
