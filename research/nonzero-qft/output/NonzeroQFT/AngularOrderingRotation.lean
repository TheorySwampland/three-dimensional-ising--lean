module

public import NonzeroQFT.AngularOrderingMargin

/-!
# Rotation and reconstruction of an ordered split

Rotating the three displacements and the cut reconstructs the original
rotation. Time reflection reverses the parameter in the left cluster. This
also gives the positions seen after absorbing the outer links.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- Either axis may serve as time by swapping the axes and negating the angle. -/
theorem planeRotation_swap_apply {i j : Fin 3} (hij : i ≠ j) (α : ℝ) (x : Point 2) :
    (planeRotation j i (-α)).mulVec x = (planeRotation i j α).mulVec x := by
  have h := complexPlaneAction_swap hij (α : ℂ) (fun k => (x k : ℂ))
  rw [← Complex.ofReal_neg, complexPlaneAction_ofReal hij.symm, complexPlaneAction_ofReal hij] at h
  exact funext fun k => Complex.ofReal_injective (congrFun h k)

/-- Native time reflection converts the opposite angle of a reflected
cluster back to the original angle. -/
theorem coordinateFieldMirror_reflect_planeRotation {i j : Fin 3} (hij : i ≠ j)
    (α : ℝ) (x : Point 2) :
    (coordinateFieldMirror i).reflect ((planeRotation i j (-α)).mulVec x) =
      (planeRotation i j α).mulVec ((coordinateFieldMirror i).reflect x) := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [coordinateFieldMirror_reflect_apply, planeRotation, coordinatePlaneRotation_mulVec_left hij,
      hij.symm]
    ring
  rcases eq_or_ne k j with rfl | hkj
  · simp [coordinateFieldMirror_reflect_apply, planeRotation, coordinatePlaneRotation_mulVec_right hij,
      hij.symm]
  · simp [coordinateFieldMirror_reflect_apply, planeRotation,
      coordinatePlaneRotation_mulVec_other hki hkj, hki]

private theorem coordinateFieldMirror_reflect_timeVec (i : Fin 3) (t : ℝ) :
    (coordinateFieldMirror i).reflect (t • Pi.single i 1) = -(t • Pi.single i (1 : ℝ)) := by
  ext j
  by_cases h : j = i
  · simp [coordinateFieldMirror_reflect_apply, h]
  · simp [coordinateFieldMirror_reflect_apply, h]

namespace AngularOrderedSplit

/-- Rotate the cuts, every link, and both clusters in their own frames. -/
def rotate {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α : ℝ) :
    AngularOrderedSplit k where
  anchor := (planeRotation i j α).mulVec D.anchor
  left := D.leftAt i j α
  right := D.rightAt i j α
  firstLink := (planeRotation i j α).mulVec D.firstLink
  middleLink := (planeRotation i j α).mulVec D.middleLink
  lastLink := (planeRotation i j α).mulVec D.lastLink

/-- Rotation of a split commutes with reconstructing the original tuple. -/
theorem reconstruct_rotate {k : ℕ} (D : AngularOrderedSplit k)
    {i j : Fin 3} (hij : i ≠ j) (α : ℝ) :
    (D.rotate i j α).reconstruct i =
      fun a => (planeRotation i j α).mulVec (D.reconstruct i a) := by
  funext a
  obtain ⟨b, rfl⟩ := (angularOrderingIndex k).surjective a
  cases b with
  | inl b =>
    simp only [reconstruct, Equiv.symm_apply_apply, rotate, leftAt,
      coordinateFieldMirror_reflect_planeRotation hij, Matrix.mulVec_add]
  | inr b =>
    cases b with
    | inl b =>
      by_cases h : b = 0 <;>
        simp only [reconstruct, Equiv.symm_apply_apply, h, ite_true, ite_false, rotate,
          Matrix.mulVec_add]
    | inr b =>
      simp only [reconstruct, Equiv.symm_apply_apply, rotate, rightAt, Matrix.mulVec_add]

/-- The linked left endpoint is the rotated physical cluster reflected about
the first middle point, then shifted back by the real half-delay. -/
theorem linkedLeft_eq_relative {k : ℕ} (D : AngularOrderedSplit k)
    (i j : Fin 3) (α t : ℝ) (a : Fin k) :
    let y := (D.rotate i j α).reconstruct i
    D.linkedLeft i j α t a =
      (coordinateFieldMirror i).reflect
        (y (angularOrderingIndex k (.inl a)) - y (angularOrderingIndex k (.inr (.inl 0)))) -
          (t / 2) • Pi.single i 1 := by
  simp only [linkedLeft, reconstruct, Equiv.symm_apply_apply, ite_true, rotate]
  change D.leftAt i j α a +
      -(coordinateFieldMirror i).reflect ((planeRotation i j α).mulVec D.firstLink -
        (t / 2) • Pi.single i 1) = _
  simp only [map_add, map_sub, coordinateFieldMirror_reflect_timeVec]
  rw [(coordinateFieldMirror i).reflect_involutive]
  abel

/-- The linked right endpoint is the rotated physical cluster based at the
second middle point, with the real half-delay subtracted. -/
theorem linkedRight_eq_relative {k : ℕ} (D : AngularOrderedSplit k)
    (i j : Fin 3) (α t : ℝ) (a : Fin k) :
    let y := (D.rotate i j α).reconstruct i
    D.linkedRight i j α t a =
      y (angularOrderingIndex k (.inr (.inr a))) -
        y (angularOrderingIndex k (.inr (.inl 1))) - (t / 2) • Pi.single i 1 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp only [linkedRight, reconstruct, Equiv.symm_apply_apply, h, ite_false, rotate]
  change D.rightAt i j α a + ((planeRotation i j α).mulVec D.lastLink -
    (t / 2) • Pi.single i 1) = _
  abel

end AngularOrderedSplit

/-- Exact real-angle reconstruction in the original labels. -/
theorem angularOrderedSplit_reconstruct_rotate {k : ℕ} {i j : Fin 3} (hij : i ≠ j)
    (x : Config 2 (2 * k + 2)) (α : ℝ) :
    ((angularOrderedSplit i x).rotate i j α).reconstruct i =
      fun a => (planeRotation i j α).mulVec (x a) := by
  rw [AngularOrderedSplit.reconstruct_rotate _ hij, angularOrderedSplit_reconstruct]

/-- Reindex once at the center angle. The reconstructed tuple at a local
angle uses those same labels at the corresponding global angle. -/
theorem angularOrderedSplit_reconstruct_at {k : ℕ} {i j : Fin 3} (hij : i ≠ j)
    (x : Config 2 (2 * k + 2)) (σ : Equiv.Perm (Fin (2 * k + 2))) (α₀ α : ℝ) :
    let x₀ : Config 2 (2 * k + 2) := fun a => (planeRotation i j α₀).mulVec (x (σ a))
    ((angularOrderedSplit i x₀).rotate i j α).reconstruct i =
      fun a => (planeRotation i j (α₀ + α)).mulVec (x (σ a)) := by
  dsimp only
  rw [angularOrderedSplit_reconstruct_rotate hij]
  funext a
  rw [Matrix.mulVec_mulVec, ← planeRotation_add hij, add_comm α α₀]

/-- A quantitative real gap controls the chart margin of a rotated
displacement after the time delay has been subtracted. -/
theorem angularTubeDelay_margin_lower {i j : Fin 3} (hij : i ≠ j)
    (x : Point 2) (α b d : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : γ ≤ (planeRotation i j α).mulVec x i) :
    γ * Real.exp (-|b|) - d ≤
      coordinateTubeMargin 0 (twoPointTubeDelay d (twoPointTubeCoordinates i
        (complexPlaneAction i j ((α : ℂ) + b * Complex.I) (fun k => (x k : ℂ))))) := by
  rw [coordinateTubeMargin_twoPointTubeDelay,
    coordinateTubeMargin_twoPointAngularChart hij x α b (hγ.trans hgap)]
  gcongr

/-- The height-controlled delay keeps each rotated displacement in the strict
tube throughout the closed range of imaginary heights. -/
theorem angularTubeDelay_margin_pos_of_height {i j : Fin 3} (hij : i ≠ j)
    (x : Point 2) (α b d : ℝ) {γ B : ℝ} (hγ : 0 < γ)
    (hgap : γ ≤ (planeRotation i j α).mulVec x i) (hb : |b| ≤ B)
    (hd : d ≤ (γ / 2) * Real.exp (-B)) :
    0 < coordinateTubeMargin 0 (twoPointTubeDelay d (twoPointTubeCoordinates i
        (complexPlaneAction i j ((α : ℂ) + b * Complex.I) (fun k => (x k : ℂ))))) := by
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hb)
  have hle := mul_le_mul_of_nonneg_left hExp hγ.le
  have hpos : 0 < γ * Real.exp (-B) := by positivity
  exact (show 0 < γ * Real.exp (-|b|) - d by linarith).trans_le
    (angularTubeDelay_margin_lower hij x α b d hγ.le hgap)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
