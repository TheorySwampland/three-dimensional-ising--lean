module

public import NonzeroQFT.AngularInduction
public import NonzeroQFT.AngularOrderingRotation
public import NonzeroQFT.InsertionPointOrbitGeometry

/-! The real Gram configuration with one midpoint insertion on each side. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom InsertionOS

/-- Split the two insertion blocks into the left cluster, middle pair and right cluster. -/
def angularMiddleBlockIndex (k : ℕ) : Fin ((1 + k) + (1 + k)) ≃ Fin k ⊕ (Fin 2 ⊕ Fin k) where
  toFun :=
    Fin.addCases (Fin.addCases (fun _ : Fin 1 => .inr (.inl 0)) Sum.inl)
      (Fin.addCases (fun _ : Fin 1 => .inr (.inl 1)) (fun a => .inr (.inr a)))
  invFun := fun
    | .inl a => Fin.castAdd (1 + k) (Fin.natAdd 1 a)
    | .inr (.inl b) =>
        if b = 0 then Fin.castAdd (1 + k) (Fin.castAdd k (0 : Fin 1))
        else Fin.natAdd (1 + k) (Fin.castAdd k (0 : Fin 1))
    | .inr (.inr a) => Fin.natAdd (1 + k) (Fin.natAdd 1 a)
  left_inv := by
    intro a
    have h : (1 : Fin 2) ≠ 0 := by decide
    refine Fin.addCases (fun l => ?_) (fun r => ?_) a
    · refine Fin.addCases (fun p => ?_) (fun l => ?_) l
      · obtain rfl := (Subsingleton.elim p (0 : Fin 1))
        simp only [Fin.addCases_left, ite_true]
      · simp only [Fin.addCases_left, Fin.addCases_right]
    · refine Fin.addCases (fun p => ?_) (fun r => ?_) r
      · obtain rfl := (Subsingleton.elim p (0 : Fin 1))
        simp only [Fin.addCases_left, Fin.addCases_right, ite_false, h]
      · simp only [Fin.addCases_right]
  right_inv := by
    have h : (1 : Fin 2) ≠ 0 := by decide
    rintro (a | (b | a))
    · simp only [Fin.addCases_left, Fin.addCases_right]
    · have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl <;>
        simp only [Fin.addCases_left, Fin.addCases_right, ite_true, ite_false, h]
    · simp only [Fin.addCases_right]

/-- Gram order lists each inserted midpoint before its own cluster. This equivalence
places the two midpoints between the left and right clusters in the reconstructed tuple. -/
def angularMiddleIndex (k : ℕ) : Fin ((1 + k) + (1 + k)) ≃ Fin (2 * k + 2) :=
  (angularMiddleBlockIndex k).trans (angularOrderingIndex k)

@[simp] theorem angularMiddleIndex_left_middle (k : ℕ) :
    angularMiddleIndex k (Fin.castAdd (1 + k) (Fin.castAdd k (0 : Fin 1))) =
      angularOrderingIndex k (.inr (.inl 0)) := by
  simp only [angularMiddleIndex, Equiv.trans_apply, angularMiddleBlockIndex, Equiv.coe_fn_mk,
    Fin.addCases_left]

@[simp] theorem angularMiddleIndex_left {k : ℕ} (a : Fin k) :
    angularMiddleIndex k (Fin.castAdd (1 + k) (Fin.natAdd 1 a)) =
      angularOrderingIndex k (.inl a) := by
  simp only [angularMiddleIndex, Equiv.trans_apply, angularMiddleBlockIndex, Equiv.coe_fn_mk,
    Fin.addCases_left, Fin.addCases_right]

@[simp] theorem angularMiddleIndex_right_middle (k : ℕ) :
    angularMiddleIndex k (Fin.natAdd (1 + k) (Fin.castAdd k (0 : Fin 1))) =
      angularOrderingIndex k (.inr (.inl 1)) := by
  simp only [angularMiddleIndex, Equiv.trans_apply, angularMiddleBlockIndex, Equiv.coe_fn_mk,
    Fin.addCases_left, Fin.addCases_right]

@[simp] theorem angularMiddleIndex_right {k : ℕ} (a : Fin k) :
    angularMiddleIndex k (Fin.natAdd (1 + k) (Fin.natAdd 1 a)) =
      angularOrderingIndex k (.inr (.inr a)) := by
  simp only [angularMiddleIndex, Equiv.trans_apply, angularMiddleBlockIndex, Equiv.coe_fn_mk,
    Fin.addCases_right]

/-- Relabeling across a cardinality equality preserves the canonical mollified density. -/
theorem mollifiedDensity_reindex (μ : FieldLaw) {m n : ℕ} (x : Config 2 n) (e : Fin m ≃ Fin n) :
    mollifiedDensity μ m (x ∘ e) = mollifiedDensity μ n x := by
  have h : m = n := by simpa using Fintype.card_congr e
  subst m
  exact mollifiedDensity_permute μ x e

namespace AngularOrderedSplit

/-- Actual real centers of the Gram moment with one midpoint insertion on each side.
The second row is displaced by the central link with its remaining delay. -/
def middleGramCenters {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) :
    Config 2 ((1 + k) + (1 + k)) :=
  Fin.append
    (fun a => (coordinateFieldMirror i).reflect.symm
      (insertionPointCenters i t 1 (D.linkedLeft i j α t) a))
    (fun a => insertionPointCenters i t 1 (D.linkedRight i j α t) a +
      (D.linkAt i j α 1 - t • Pi.single i 1))

/-- The common origin of the Gram tuple is half a delay past the first rotated
middle point. -/
def middleGramAnchor {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) : Point 2 :=
  (D.rotate i j α).reconstruct i (angularOrderingIndex k (.inr (.inl 0))) +
    (t / 2) • Pi.single i 1

/-- The central link is the second rotated midpoint minus the first. -/
theorem linkAt_one_eq_middle_sub {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α : ℝ) :
    D.linkAt i j α 1 =
      (D.rotate i j α).reconstruct i (angularOrderingIndex k (.inr (.inl 1))) -
      (D.rotate i j α).reconstruct i (angularOrderingIndex k (.inr (.inl 0))) := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [linkAt, link, reconstruct, rotate, h]

/-- Translating the actual Gram tuple by the common origin gives the rotated
reconstructed tuple in the explicit Gram labels. -/
theorem middleGramCenters_add_anchor {k : ℕ} (D : AngularOrderedSplit k)
    (i j : Fin 3) (α t : ℝ) :
    (fun a => D.middleGramCenters i j α t a + D.middleGramAnchor i j α t) =
      (D.rotate i j α).reconstruct i ∘ angularMiddleIndex k := by
  let m := coordinateFieldMirror i
  let v : Point 2 := Pi.single i 1
  have hsymm (x : Point 2) : m.reflect.symm x = m.reflect x := by
    apply m.reflect.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, m.reflect_involutive]
  have hreflect (s : ℝ) : m.reflect (s • v) = -(s • v) := by
    rw [map_smul, show m.reflect v = -v from (coordinate_isForwardNormal i).reflected, smul_neg]
  have hdelay : t • v = (t / 2) • v + (t / 2) • v := by
    rw [← add_smul, add_halves]
  have hleft (a : Fin k) := D.linkedLeft_eq_relative i j α t a
  have hright (a : Fin k) := D.linkedRight_eq_relative i j α t a
  have hlink := D.linkAt_one_eq_middle_sub i j α
  funext a
  refine Fin.addCases (fun l => ?_) (fun r => ?_) a
  · refine Fin.addCases (fun p => ?_) (fun l => ?_) l
    · obtain rfl := Subsingleton.elim p (0 : Fin 1)
      simp only [middleGramCenters, Fin.append_left, insertionPointCenters_castAdd, Fin.val_zero,
        Nat.cast_zero, zero_mul, zero_smul, add_zero, Function.comp_apply,
        angularMiddleIndex_left_middle, middleGramAnchor]
      change m.reflect.symm ((t / 2) • v) + _ = _
      rw [hsymm, hreflect]
      abel
    · simp only [middleGramCenters, Fin.append_left, insertionPointCenters_natAdd, Nat.cast_one,
        one_mul, Function.comp_apply, angularMiddleIndex_left, middleGramAnchor]
      change m.reflect.symm (D.linkedLeft i j α t l + t • v) + _ = _
      rw [hsymm, hleft l]
      change m.reflect (m.reflect _ - (t / 2) • v + t • v) + _ = _
      rw [map_add, map_sub, m.reflect_involutive, hreflect, hreflect, hdelay]
      abel
  · refine Fin.addCases (fun p => ?_) (fun r => ?_) r
    · obtain rfl := Subsingleton.elim p (0 : Fin 1)
      simp only [middleGramCenters, Fin.append_right, insertionPointCenters_castAdd, Fin.val_zero,
        Nat.cast_zero, zero_mul, zero_smul, add_zero, Function.comp_apply,
        angularMiddleIndex_right_middle, middleGramAnchor]
      change (t / 2) • v + (D.linkAt i j α 1 - t • v) + _ = _
      rw [hlink, hdelay]
      abel
    · simp only [middleGramCenters, Fin.append_right, insertionPointCenters_natAdd, Nat.cast_one,
        one_mul, Function.comp_apply, angularMiddleIndex_right, middleGramAnchor]
      rw [hright r, hlink]
      abel

/-- The same reconstruction written pointwise as a rotation of the original split. -/
theorem middleGramCenters_add_anchor_rotate {k : ℕ} (D : AngularOrderedSplit k)
    {i j : Fin 3} (hij : i ≠ j) (α t : ℝ) :
    (fun a => D.middleGramCenters i j α t a + D.middleGramAnchor i j α t) =
      fun a => (planeRotation i j α).mulVec (D.reconstruct i (angularMiddleIndex k a)) := by
  rw [D.middleGramCenters_add_anchor, D.reconstruct_rotate hij]
  rfl

/-- The Gram tuple is separated whenever the rotated reconstructed tuple is separated. -/
theorem middleGramCenters_injective {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ)
    (hx : Function.Injective ((D.rotate i j α).reconstruct i)) :
    Function.Injective (D.middleGramCenters i j α t) := by
  have h := D.middleGramCenters_add_anchor i j α t
  intro a b hab
  apply (angularMiddleIndex k).injective
  apply hx
  change (((D.rotate i j α).reconstruct i) ∘ angularMiddleIndex k) a =
    (((D.rotate i j α).reconstruct i) ∘ angularMiddleIndex k) b
  rw [← h]
  exact congrArg (fun y => y + D.middleGramAnchor i j α t) hab

/-- The stationary canonical density of the Gram tuple equals the density of
the rotated tuple in its original labels. -/
theorem mollifiedDensity_middleGramCenters {k : ℕ} (D : AngularOrderedSplit k)
    {μ : FieldLaw} (hT : TranslationInvariantMoments μ) (i j : Fin 3) (α t : ℝ) :
    mollifiedDensity μ ((1 + k) + (1 + k)) (D.middleGramCenters i j α t) =
      mollifiedDensity μ (2 * k + 2) ((D.rotate i j α).reconstruct i) := by
  calc
    _ = mollifiedDensity μ ((1 + k) + (1 + k))
        (fun a => D.middleGramCenters i j α t a + D.middleGramAnchor i j α t) :=
      (mollifiedDensity_translate hT _ _).symm
    _ = _ := by rw [D.middleGramCenters_add_anchor]; exact mollifiedDensity_reindex μ _ _

end AngularOrderedSplit

end ConstructiveQFT.Model.Ising3D.ScalingLimit
