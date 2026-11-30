module

public import NonzeroQFT.AngularSortedStrip
public import NonzeroQFT.InsertionActual
public import NonzeroQFT.OrderedProductRealGram

/-! The real opposite-angle point-word Gram identity from the preceding
even-order rotation invariance. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom
open scoped InnerProductSpace

/-- Both halves of an opposite-angle Gram configuration have undergone the
same rotation after the first half is reflected. -/
theorem reflectedAppend_opposite_planeRotation {k : ℕ} {i j : Fin 3}
    (hij : i ≠ j) (x : Config 2 k) (α s : ℝ) :
    let Y (u : ℝ) := planeConfigRotation i j hij u x
    let m := coordinateFieldMirror i
    Fin.append (fun a => m.reflect.symm (Y (α - s) a)) (Y (α + s)) =
      planeConfigRotation i j hij s (Fin.append (fun a => m.reflect.symm (Y α a)) (Y α)) := by
  let Y (u : ℝ) := planeConfigRotation i j hij u x
  let m := coordinateFieldMirror i
  have hm (v : Point 2) : m.reflect.symm v = m.reflect v := by
    apply m.reflect.injective
    rw [m.reflect.apply_symm_apply, m.reflect_involutive]
  have hy (u b : ℝ) (a : Fin k) : Y (u + b) a = (planeRotation i j u).mulVec (Y b a) := by
    simp only [Y, planeConfigRotation, rotationConfigEquiv_apply, planeRotation_add hij,
      Matrix.mulVec_mulVec]
  dsimp only
  funext a
  refine Fin.addCases (fun b => ?_) (fun b => ?_) a
  · simp only [planeConfigRotation, rotationConfigEquiv_apply, Fin.append_left]
    change m.reflect.symm (Y (α - s) b) =
      (planeRotation i j s).mulVec (m.reflect.symm (Y α b))
    rw [hm, hm, show α - s = -s + α by ring, hy]
    exact coordinateFieldMirror_reflect_planeRotation hij s (Y α b)
  · simp only [planeConfigRotation, rotationConfigEquiv_apply, Fin.append_right]
    change Y (α + s) b = (planeRotation i j s).mulVec (Y α b)
    rw [add_comm α s, hy]

/-- The separated representative inherits the rotation identity off the
coincidence locus. -/
theorem SeparatedKernelPlaneInvariant.separatedMollifiedDensity
    {μ : FieldLaw} {n : ℕ} (h : SeparatedKernelPlaneInvariant (mollifiedDensity μ) n) :
    SeparatedKernelPlaneInvariant (separatedMollifiedDensity μ) n := by
  intro i j hij θ x hx
  have hx' : Function.Injective (planeConfigRotation i j hij θ x) :=
    (rotationPointEquiv _ (planeRotation_orthogonal hij θ)).injective.comp hx
  rw [separatedMollifiedDensity_of_injective hx', separatedMollifiedDensity_of_injective hx]
  exact h i j hij θ x hx

namespace InsertionOS

/-- The lower even-order rotation identity fixes the Gram value of oppositely
rotated real point words, also around a nonzero real center. -/
theorem inner_pointWord_opposite_rotation_eq_self
    {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel} {k : ℕ} {i j : Fin 3}
    (D : Datum μ (coordinateFieldMirror i))
    (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M K)
    (hcont : ContinuousOn (K (k + k)) {z | Function.Injective z})
    (hprev : SeparatedKernelPlaneInvariant K (k + k))
    (hij : i ≠ j) {x : Config 2 k} (hx : Function.Injective x)
    {U : Set ℝ} {v : ℝ → Hilbert D}
    (hword : ∀ α ∈ U, IsPointWord D (planeConfigRotation i j hij α x) (v α))
    (hpos : ∀ α ∈ U, ∀ a, 0 < (planeConfigRotation i j hij α x a) i)
    {α s : ℝ} (hα : α ∈ U) (hleft : α - s ∈ U) (hright : α + s ∈ U) :
    ⟪v (α - s), v (α + s)⟫_ℂ = ⟪v α, v α⟫_ℂ := by
  let Y (u : ℝ) := planeConfigRotation i j hij u x
  let m := coordinateFieldMirror i
  let g (a b : ℝ) : Config 2 (k + k) := Fin.append (fun c => m.reflect.symm (Y a c)) (Y b)
  have hI (a : ℝ) : Function.Injective (Y a) :=
    (rotationPointEquiv _ (planeRotation_orthogonal hij a)).injective.comp hx
  have htime : ∀ a ∈ U, ∀ b, 0 < m.level (Y a b) := hpos
  have hm := (coordinate_packetNormal i).level_reflect
  have hgram (a b : ℝ) (ha : a ∈ U) (hb : b ∈ U) :
      ⟪v a, v b⟫_ℂ = (K (k + k) (g a b) : ℂ) :=
    inner_of_isPointWord_of_continuousOn hM hK hcont hm
      (hword a ha) (hword b hb) (hI a) (hI b) (htime a ha) (htime b hb)
  rw [hgram (α - s) (α + s) hleft hright, hgram α α hα hα]
  rw [show g (α - s) (α + s) = planeConfigRotation i j hij s (g α α)
    from reflectedAppend_opposite_planeRotation hij x α s,
    hprev i j hij s (g α α)
      (injective_reflected_append_of_positive hm (hI α) (hI α) (htime α hα) (htime α hα))]

end InsertionOS

end ConstructiveQFT.Model.Ising3D.ScalingLimit
