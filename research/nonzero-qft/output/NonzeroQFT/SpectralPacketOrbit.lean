module

public import NonzeroQFT.HankelPacket
import NonzeroQFT.OSTensorPower
import NonzeroQFT.OSCutoffProduct

/-! The finite cubic orbit of a compact field polynomial and the action of the native mirrors. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped Topology

/-- A label for each signed coordinate permutation, even when some transformed
polynomials coincide. A true sign bit negates the corresponding output coordinate. -/
abbrev CubicLabel := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

namespace CubicLabel

/-- The signed coordinate permutation of physical positions. -/
def pointEquiv (q : CubicLabel) : Point 2 ≃L[ℝ] Point 2 :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 3 => ℝ) q.1).symm.trans
    (ContinuousLinearEquiv.piCongrRight fun i : Fin 3 =>
      if q.2 i then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ)

@[simp] theorem pointEquiv_apply (q : CubicLabel) (x : Point 2) (i : Fin 3) :
    q.pointEquiv x i = if q.2 i then -x (q.1 i) else x (q.1 i) := by
  simp only [pointEquiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.piCongrRight_apply]
  split_ifs <;> rfl

/-- Label the composition obtained by precomposing `q` with `r` on physical positions. -/
def precompose (r q : CubicLabel) : CubicLabel :=
  (q.1.trans r.1, fun i => Bool.xor (q.2 i) (r.2 (q.1 i)))

@[simp] theorem pointEquiv_precompose (r q : CubicLabel) (x : Point 2) :
    (r.precompose q).pointEquiv x = q.pointEquiv (r.pointEquiv x) := by
  ext i
  simp only [pointEquiv_apply, precompose, Equiv.trans_apply]
  by_cases hq : q.2 i = true <;> by_cases hr : r.2 (q.1 i) = true <;> simp_all

/-- Invert the signed permutation represented by a label. -/
def inverse (r : CubicLabel) : CubicLabel := (r.1.symm, fun i => r.2 (r.1.symm i))

/-- Precomposition by a cubic symmetry permutes the full finite set of orbit labels. -/
def orbitLabelEquiv (r : CubicLabel) : Equiv.Perm CubicLabel where
  toFun := r.precompose
  invFun := r.inverse.precompose
  left_inv q := by
    apply Prod.ext
    · ext i
      simp [precompose, inverse]
    · funext i
      simp only [precompose, inverse, Equiv.trans_apply, Equiv.symm_apply_apply]
      cases q.2 i <;> cases r.2 (q.1 i) <;> rfl
  right_inv q := by
    apply Prod.ext
    · ext i
      simp [precompose, inverse]
    · funext i
      simp only [precompose, inverse, Equiv.trans_apply]
      cases q.2 i <;> cases r.2 (r.1.symm (q.1 i)) <;> rfl

/-- Pull back a real smearing by the physical signed permutation. -/
def orbitProbe (q : CubicLabel) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ q.pointEquiv

@[simp] theorem orbitProbe_apply (q : CubicLabel) (f : RealTest) (x : Point 2) :
    q.orbitProbe f x = f (q.pointEquiv x) := rfl

theorem hasCompactSupport_orbitProbe (q : CubicLabel) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (q.orbitProbe f : Point 2 → ℝ) :=
  hf.comp_homeomorph q.pointEquiv.toHomeomorph

/-- Relabeling the orbit gives precisely the reflected smearing. -/
theorem reflectTest_orbitProbe (r : CubicLabel) (m : FieldMirror)
    (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x) (q : CubicLabel) (f : RealTest) :
    m.reflectTest (q.orbitProbe f) = (r.orbitLabelEquiv q).orbitProbe f := by
  apply SchwartzMap.ext
  intro x
  change f (q.pointEquiv (m.reflect x)) = f ((r.precompose q).pointEquiv x)
  rw [pointEquiv_precompose, hr]

/-- The label that negates one coordinate. -/
def coordinate (i : Fin 3) : CubicLabel := (Equiv.refl _, fun j => decide (j = i))

/-- The label that exchanges two coordinates. -/
def diagonal (i j : Fin 3) : CubicLabel := (Equiv.swap i j, fun _ => false)

/-- The label that exchanges two coordinates and negates both of them. -/
def negativeDiagonal (i j : Fin 3) : CubicLabel :=
  ((coordinate j).precompose (diagonal i j)).precompose (coordinate j)

theorem coordinate_pointEquiv (i : Fin 3) (x : Point 2) :
    (coordinate i).pointEquiv x = (coordinateFieldMirror i).reflect x := by
  ext j
  by_cases hj : j = i <;> simp [pointEquiv_apply, coordinate, coordinateFieldMirror, hj]

theorem diagonal_pointEquiv (i j : Fin 3) (hij : i ≠ j) (x : Point 2) :
    (diagonal i j).pointEquiv x = (diagonalFieldMirror i j hij).reflect x := by
  ext k
  simp only [pointEquiv_apply, diagonal, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem negativeDiagonal_pointEquiv (i j : Fin 3) (hij : i ≠ j) (x : Point 2) :
    (negativeDiagonal i j).pointEquiv x = (negativeDiagonalFieldMirror i j hij).reflect x := by
  simp only [negativeDiagonal, pointEquiv_precompose, coordinate_pointEquiv,
    diagonal_pointEquiv i j hij, negativeDiagonalFieldMirror, ContinuousLinearEquiv.trans_apply]

private theorem involutive_orbitLabelEquiv_of_inverse_eq (r : CubicLabel) (hr : r.inverse = r) :
    Function.Involutive r.orbitLabelEquiv := by
  intro q
  have h := r.orbitLabelEquiv.symm_apply_apply q
  change r.inverse.precompose (r.precompose q) = q at h
  rwa [hr] at h

theorem coordinate_orbitLabelEquiv_involutive (i : Fin 3) :
    Function.Involutive (coordinate i).orbitLabelEquiv :=
  involutive_orbitLabelEquiv_of_inverse_eq _ rfl

theorem diagonal_orbitLabelEquiv_involutive (i j : Fin 3) :
    Function.Involutive (diagonal i j).orbitLabelEquiv :=
  involutive_orbitLabelEquiv_of_inverse_eq _ (by simp [inverse, diagonal])

theorem negativeDiagonal_orbitLabelEquiv_involutive (i j : Fin 3) :
    Function.Involutive (negativeDiagonal i j).orbitLabelEquiv := by
  apply involutive_orbitLabelEquiv_of_inverse_eq
  apply Prod.ext
  · simp [inverse, negativeDiagonal, precompose, coordinate, diagonal]
  · funext k
    simp [inverse, negativeDiagonal, precompose, coordinate, diagonal, Bool.xor_comm]

/-- The real smearings of the actual field polynomial at a finite orbit label. -/
def orbitFamily {k : ℕ} {n : Fin k → ℕ} (f : (i : Fin k) → Fin (n i) → RealTest)
    (q : CubicLabel) (i : Fin k) (j : Fin (n i)) : RealTest := q.orbitProbe (f i j)

theorem hasCompactSupport_orbitFamily {k : ℕ} {n : Fin k → ℕ}
    {f : (i : Fin k) → Fin (n i) → RealTest}
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) (q : CubicLabel) (i : Fin k)
    (j : Fin (n i)) : HasCompactSupport (orbitFamily f q i j : Point 2 → ℝ) :=
  q.hasCompactSupport_orbitProbe (hf i j)

/-- The same native mirror relabels every smearing in the polynomial. -/
theorem reflectTest_orbitFamily (r : CubicLabel) (m : FieldMirror)
    (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    {k : ℕ} {n : Fin k → ℕ} (f : (i : Fin k) → Fin (n i) → RealTest)
    (q : CubicLabel) (i : Fin k) (j : Fin (n i)) :
    m.reflectTest (orbitFamily f q i j) = orbitFamily f (r.orbitLabelEquiv q) i j :=
  r.reflectTest_orbitProbe m hr q (f i j)

end CubicLabel

/-- Native reflection preserves the actual mixed moments at every positive mesh. -/
theorem FieldMirror.cutoff_mixedMoment_reflect (m : FieldMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (f : Fin n → RealTest) :
    mixedMoment (probeFieldLaw ν p a) (fun i => m.reflectTest (f i)) =
      mixedMoment (probeFieldLaw ν p a) f := by
  obtain ⟨F, hF⟩ := exists_realTensor n f
  obtain ⟨G, hG⟩ := exists_realTensor n (fun i => m.reflectTest (f i))
  have hcut := cutoffJointMoment_reindex ν p ha m.site
    (fun z => hν.tupleMoment_relabel m.site m.mem_box (fun r σ => m.weight_invariant r β σ) z)
    F G (fun z => by rw [hG, hF]; simp only [m.reflectTest_apply, m.reflect_grid])
  rw [cutoffJointMoment_eq_mixedMoment ν p (isMagnetizationAtMesh ha) _ _ hG,
    cutoffJointMoment_eq_mixedMoment ν p (isMagnetizationAtMesh ha) _ _ hF] at hcut
  exact Complex.ofReal_injective hcut

/-- Native reflection symmetry passes to each mixed moment of the tangent. -/
theorem FieldMirror.tangent_mixedMoment_reflect (m : FieldMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : ∀ j, 0 < a j)
    (hm : ProbeMomentsConverge ν p a μ) {n : ℕ} (f : Fin n → RealTest) :
    mixedMoment μ (fun i => m.reflectTest (f i)) = mixedMoment μ f :=
  tendsto_nhds_unique (hm n (fun i => m.reflectTest (f i))).2.2
    ((hm n f).2.2.congr fun j => (m.cutoff_mixedMoment_reflect hν p (ha j) f).symm)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
