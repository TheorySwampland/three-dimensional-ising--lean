module

public import NonzeroQFT.AngularOrderingRotation
public import NonzeroQFT.AngularRectangle
public import NonzeroQFT.TranslationOperator

/-!
# The three translated links of an angular insertion

The complex links act on the original polynomial OS Hilbert space. The time
delays are half a delay at each endpoint and a full delay in the middle.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set

/-- The delays for the first, middle and last links. -/
def angularLinkDelay (t : ℝ) (a : Fin 3) : ℝ := ![t / 2, t, t / 2] a

@[simp] theorem angularLinkDelay_zero (t : ℝ) : angularLinkDelay t 0 = t / 2 := rfl
@[simp] theorem angularLinkDelay_one (t : ℝ) : angularLinkDelay t 1 = t := rfl
@[simp] theorem angularLinkDelay_two (t : ℝ) : angularLinkDelay t 2 = t / 2 := rfl

theorem angularLinkDelay_le {t : ℝ} (ht : 0 ≤ t) (a : Fin 3) : angularLinkDelay t a ≤ t := by
  fin_cases a <;> simp [angularLinkDelay] <;> linarith

/-- The height-dependent delay in (A44). -/
def angularHeightDelay (t₀ b : ℝ) : ℝ := t₀ * Real.exp (-(b + 1))

theorem angularHeightDelay_pos {t₀ : ℝ} (ht₀ : 0 < t₀) (b : ℝ) :
    0 < angularHeightDelay t₀ b := mul_pos ht₀ (Real.exp_pos _)

theorem angularHeightDelay_le {t₀ b : ℝ} (ht₀ : 0 ≤ t₀) (hb : 0 ≤ b + 1) :
    angularHeightDelay t₀ b ≤ t₀ :=
  mul_le_of_le_one_right ht₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))

/-- The real links retain nonnegative time under the height-dependent delay. -/
theorem angularLinkDelay_height_le {t₀ b γ : ℝ} (ht₀ : 0 ≤ t₀) (hγ : 0 ≤ γ)
    (ht₀γ : t₀ ≤ γ / 2) (hb : 0 ≤ b + 1) (l : Fin 3) :
    angularLinkDelay (angularHeightDelay t₀ b) l ≤ γ := by
  have ht : 0 ≤ angularHeightDelay t₀ b := mul_nonneg ht₀ (Real.exp_pos _).le
  exact (angularLinkDelay_le ht l).trans ((angularHeightDelay_le ht₀ hb).trans
    (ht₀γ.trans (half_le_self hγ)))

/-- Rotate a physical displacement, place its time coordinate first, and subtract
the prescribed delay there. -/
def angularLinkPoint (i j : Fin 3) (d : Point 2) (δ : ℝ) (u : ℂ) : Fin 3 → ℂ :=
  twoPointTubeDelay δ (twoPointTubeCoordinates i
    (complexPlaneAction i j u (fun k => (d k : ℂ))))

theorem differentiable_angularLinkPoint (i j : Fin 3) (d : Point 2) (δ : ℝ) :
    Differentiable ℂ (angularLinkPoint i j d δ) :=
  (differentiable_twoPointTubeDelay δ).comp
    ((differentiable_twoPointTubeCoordinates i).comp (differentiable_complexPlaneAction i j _))

/-- The physical displacement at a real angle, including its time delay. -/
def angularLinkDisplacement (i j : Fin 3) (d : Point 2) (δ α : ℝ) : Point 2 :=
  (planeRotation i j α).mulVec d - δ • Pi.single i 1

@[simp] theorem angularLinkDisplacement_time (i j : Fin 3) (d : Point 2) (δ α : ℝ) :
    angularLinkDisplacement i j d δ α i = (planeRotation i j α).mulVec d i - δ := by
  simp [angularLinkDisplacement]

/-- The delayed complex chart at a real angle is the chart of the actual
delayed real displacement. -/
theorem angularLinkPoint_ofReal {i j : Fin 3} (hij : i ≠ j) (d : Point 2) (δ α : ℝ) :
    angularLinkPoint i j d δ α =
      twoPointTubeCoordinates i (fun k => (angularLinkDisplacement i j d δ α k : ℂ)) := by
  unfold angularLinkPoint
  rw [complexPlaneAction_ofReal hij]
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [twoPointTubeDelay, twoPointTubeCoordinates]
  · simp [twoPointTubeDelay, twoPointTubeCoordinates, angularLinkDisplacement, Fin.succAbove_ne]

namespace AngularOrderedSplit

/-- The delayed translation corresponding to a real link of the ordered split. -/
def realLink {k : ℕ} (S : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) (a : Fin 3) : Point 2 :=
  angularLinkDisplacement i j (S.link a) (angularLinkDelay t a) α

@[simp] theorem realLink_zero {k : ℕ} (S : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) :
    S.realLink i j α t 0 = S.linkAt i j α 0 - (t / 2) • Pi.single i 1 := rfl

@[simp] theorem realLink_one {k : ℕ} (S : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) :
    S.realLink i j α t 1 = S.linkAt i j α 1 - t • Pi.single i 1 := rfl

@[simp] theorem realLink_two {k : ℕ} (S : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) :
    S.realLink i j α t 2 = S.linkAt i j α 2 - (t / 2) • Pi.single i 1 := rfl

theorem realLink_time_nonneg {k : ℕ} (S : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ)
    (a : Fin 3) (h : angularLinkDelay t a ≤ S.linkAt i j α a i) :
    0 ≤ S.realLink i j α t a i := by
  rw [realLink, angularLinkDisplacement_time]
  exact sub_nonneg.mpr h

end AngularOrderedSplit

namespace InsertionOS

open NonzeroQFT

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)

/-- The actual OS translation operator at one rotated, delayed link. -/
def angularOrderedLinkOperator {k : ℕ} (S : AngularOrderedSplit k) (t : ℝ) (l : Fin 3)
    (u : ℂ) : Hilbert D →L[ℂ] Hilbert D :=
  tangentTranslationOperator ν p ha hw hm i
    (angularLinkPoint i j (S.link l) (angularLinkDelay t l) u)

/-- Each link is a contraction on the common OS Hilbert space. -/
theorem norm_angularOrderedLinkOperator_le_one {k : ℕ} (S : AngularOrderedSplit k)
    (t : ℝ) (l : Fin 3) (u : ℂ) :
    ‖angularOrderedLinkOperator ν p ha hw hm i j S t l u‖ ≤ 1 :=
  norm_tangentTranslationOperator_le_one ν p ha hw hm i _

/-- A strictly positive real link gap ensures holomorphy on both sides of the
real axis up to the height in (A44), including at the edges. -/
theorem differentiableAt_angularOrderedLinkOperator_height {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (l : Fin 3) {γ t₀ b : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (ht₀γ : t₀ ≤ γ / 2) {u : ℂ}
    (hgap : γ ≤ S.linkAt i j u.re l i) (hu : |u.im| ≤ b + 1) :
    DifferentiableAt ℂ
      (angularOrderedLinkOperator ν p ha hw hm i j S (angularHeightDelay t₀ b) l) u := by
  let t := angularHeightDelay t₀ b
  have ht : 0 ≤ t := mul_nonneg ht₀ (Real.exp_pos _).le
  have hd : angularLinkDelay t l ≤ (γ / 2) * Real.exp (-(b + 1)) :=
    (angularLinkDelay_le ht l).trans (mul_le_mul_of_nonneg_right ht₀γ (Real.exp_pos _).le)
  have hmargin : 0 < coordinateTubeMargin 0
      (angularLinkPoint i j (S.link l) (angularLinkDelay t l) u) := by
    nth_rw 1 [← Complex.re_add_im u]
    exact angularTubeDelay_margin_pos_of_height hij (S.link l) u.re u.im
      (angularLinkDelay t l) hγ hgap hu hd
  exact ((differentiableOn_tangentTranslationOperator ν p ha hw hm i).differentiableAt
    ((isOpen_lt continuous_const continuous_spectralTubeMargin).mem_nhds hmargin)).comp u
    (differentiable_angularLinkPoint i j (S.link l) (angularLinkDelay t l) u)

/-- The link is holomorphic and continuous through the closure of any angular
region with the stated real-gap and signed-height bounds. -/
theorem diffContOnCl_angularOrderedLinkOperator_height {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (l : Fin 3) {γ t₀ b : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (ht₀γ : t₀ ≤ γ / 2) {U : Set ℂ}
    (hU : ∀ u ∈ closure U, γ ≤ S.linkAt i j u.re l i ∧ |u.im| ≤ b + 1) :
    DiffContOnCl ℂ
      (angularOrderedLinkOperator ν p ha hw hm i j S (angularHeightDelay t₀ b) l) U := by
  have hC : DifferentiableOn ℂ
      (angularOrderedLinkOperator ν p ha hw hm i j S (angularHeightDelay t₀ b) l) (closure U) :=
    fun u hu => (differentiableAt_angularOrderedLinkOperator_height ν p ha hw hm i j S hij l
      hγ ht₀ ht₀γ (hU u hu).1 (hU u hu).2).differentiableWithinAt
  exact ⟨hC.mono subset_closure, hC.continuousOn⟩

/-- Specialization to the upper rectangle used for propagation of the cutoff error. -/
theorem diffContOnCl_angularOrderedLinkOperator_rectangle {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (l : Fin 3) {γ t₀ b r : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (ht₀γ : t₀ ≤ γ / 2)
    (hgap : ∀ α ∈ Icc (-r) r, γ ≤ S.linkAt i j α l i) :
    DiffContOnCl ℂ
      (angularOrderedLinkOperator ν p ha hw hm i j S (angularHeightDelay t₀ b) l)
      (angularRectangle r (b + 1)) := by
  apply diffContOnCl_angularOrderedLinkOperator_height ν p ha hw hm i j S hij l hγ ht₀ ht₀γ
  let V : Set ℂ := {u | u.re ∈ Icc (-r) r ∧ u.im ∈ Icc 0 (b + 1)}
  have hV : IsClosed V := (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)
  have hsubset : closure (angularRectangle r (b + 1)) ⊆ V :=
    closure_minimal (fun _ hu => ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩) hV
  intro u hu
  exact ⟨hgap u.re (hsubset hu).1, by
    rw [abs_of_nonneg (hsubset hu).2.1]
    exact (hsubset hu).2.2⟩

/-- The height bound also covers the rectangle of either signed height
centered at an arbitrary real angle. -/
theorem diffContOnCl_angularOrderedLinkOperator_centered {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (l : Fin 3) {γ t₀ b c r : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (ht₀γ : t₀ ≤ γ / 2)
    (hgap : ∀ α, |α - c| ≤ r → γ ≤ S.linkAt i j α l i) :
    DiffContOnCl ℂ
      (angularOrderedLinkOperator ν p ha hw hm i j S (angularHeightDelay t₀ b) l)
      {u | |u.re - c| < r ∧ |u.im| < b + 1} := by
  apply diffContOnCl_angularOrderedLinkOperator_height ν p ha hw hm i j S hij l hγ ht₀ ht₀γ
  let V : Set ℂ := {u | |u.re - c| ≤ r ∧ |u.im| ≤ b + 1}
  have hV : IsClosed V :=
    (isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  have hsubset : closure {u : ℂ | |u.re - c| < r ∧ |u.im| < b + 1} ⊆ V :=
    closure_minimal (fun _ hu => ⟨hu.1.le, hu.2.le⟩) hV
  exact fun u hu => ⟨hgap u.re (hsubset hu).1, (hsubset hu).2⟩

end InsertionOS

end ConstructiveQFT.Model.Ising3D.ScalingLimit
