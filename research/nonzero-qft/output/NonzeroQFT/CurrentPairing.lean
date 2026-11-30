module

public import NonzeroQFT.GriffithsBox
public import NonzeroQFT.WickBox
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! From a single-partner spin inequality to the permutation form of the Wick bound. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The one-step inequality with the first label as anchor. The residual product erases
the two insertion labels, allowing several labels to represent the same site. -/
def HasFreeBoxSpinPairStep (β : ℝ) : Prop :=
  ∀ (r k : ℕ) (z : Fin (k + 1) × Fin 2 → Site), (∀ i, z i ∈ box r) →
    boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i)) ≤
      ∑ j : {j : Fin (k + 1) × Fin 2 // j ≠ (0, 0)},
        boxExpectation r β .free (fun σ =>
          localSpin .free σ (z (0, 0)) * localSpin .free σ (z j.val)) *
        boxExpectation r β .free (fun σ =>
          ∏ i ∈ (Finset.univ.erase (0, 0)).erase j.val, localSpin .free σ (z i))

private abbrev Labels (k : ℕ) := Fin k × Fin 2
private abbrev Partner (k : ℕ) := {j : Labels (k + 1) // j ≠ (0, 0)}
private abbrev FixAnchor (k : ℕ) := {π : Equiv.Perm (Labels (k + 1)) // π (0, 0) = (0, 0)}
private abbrev FixPair (k : ℕ) :=
  {π : Equiv.Perm (Labels (k + 1)) // π (0, 0) = (0, 0) ∧ π (0, 1) = (0, 1)}

private theorem fst_ne_zero_iff {k : ℕ} (x : Labels (k + 1)) :
    x.1 ≠ 0 ↔ x ≠ (0, 0) ∧ x ≠ (0, 1) := by
  rcases x with ⟨l, b⟩
  fin_cases b <;> simp

private def tailEquiv (k : ℕ) : Labels k ≃ {x : Labels (k + 1) // x.1 ≠ 0} where
  toFun x := ⟨(x.1.succ, x.2), Fin.succ_ne_zero _⟩
  invFun x := (x.val.1.pred x.property, x.val.2)
  left_inv x := by simp
  right_inv x := by ext <;> simp

private theorem swap_partner_anchor {k : ℕ} (j : Partner k) :
    Equiv.swap (0, 1) j.val (0, 0) = (0, 0) :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm j.property)

/-- The remaining labels after removing the anchor `(0, 0)` and its partner. -/
@[no_expose] def wickTailAfter {k : ℕ}
    (j : {j : Fin (k + 1) × Fin 2 // j ≠ (0, 0)}) :
    (Fin k × Fin 2) ≃ {x : Fin (k + 1) × Fin 2 // x ≠ (0, 0) ∧ x ≠ j.val} :=
  (tailEquiv k).trans <| (Equiv.swap (0, 1) j.val).subtypeEquiv fun x => by
    let e := Equiv.swap (0, 1) j.val
    have ha : e x ≠ e (0, 0) ↔ x ≠ (0, 0) := e.injective.ne_iff
    have hb : e x ≠ e (0, 1) ↔ x ≠ (0, 1) := e.injective.ne_iff
    simpa only [e, fst_ne_zero_iff, swap_partner_anchor, Equiv.swap_apply_left] using
      (and_congr ha hb).symm

private theorem wickTailAfter_apply {k : ℕ} (j : Partner k) (x : Labels k) :
    (wickTailAfter j x).val = Equiv.swap (0, 1) j.val (x.1.succ, x.2) := rfl

private theorem prod_wickTailAfter {k : ℕ} (j : Partner k) (f : Labels (k + 1) → ℝ) :
    (∏ i : Labels k, f (wickTailAfter j i).val) =
      ∏ i ∈ (Finset.univ.erase (0, 0)).erase j.val, f i := by
  let s : Finset (Labels (k + 1)) := (Finset.univ.erase (0, 0)).erase j.val
  have hm (x : Labels (k + 1)) : x ≠ (0, 0) ∧ x ≠ j.val ↔ x ∈ s := by
    simp [s, and_comm]
  let e := (wickTailAfter j).trans (Equiv.subtypeEquivRight hm)
  exact (e.prod_comp (fun x : s => f x.val)).trans (Finset.prod_coe_sort s f)

private def fixPairEquiv (k : ℕ) : Equiv.Perm (Labels k) ≃ FixPair k := by
  let p (x : Labels (k + 1)) : Prop := x.1 ≠ 0
  let e : Labels k ≃ Subtype p := tailEquiv k
  let extend (π : Equiv.Perm (Labels k)) : FixPair k :=
    ⟨Equiv.Perm.ofSubtype (e.permCongr π),
      Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [p]),
      Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [p])⟩
  refine Equiv.ofBijective extend ⟨?_, ?_⟩
  · intro π ρ h
    exact e.permCongr.injective (Equiv.Perm.ofSubtype_injective (congrArg Subtype.val h))
  · intro π
    have hp (x : Labels (k + 1)) : p (π.val x) ↔ p x := by
      have ha : π.val x ≠ π.val (0, 0) ↔ x ≠ (0, 0) := π.val.injective.ne_iff
      have hb : π.val x ≠ π.val (0, 1) ↔ x ≠ (0, 1) := π.val.injective.ne_iff
      simpa only [p, fst_ne_zero_iff, π.property.1, π.property.2] using and_congr ha hb
    have hm (x : Labels (k + 1)) (hx : π.val x ≠ x) : p x :=
      (fst_ne_zero_iff x).mpr ⟨fun h => hx (h ▸ π.property.1), fun h => hx (h ▸ π.property.2)⟩
    refine ⟨e.permCongr.symm (π.val.subtypePerm hp), Subtype.ext ?_⟩
    change Equiv.Perm.ofSubtype (e.permCongr (e.permCongr.symm _)) = π.val
    rw [Equiv.apply_symm_apply, Equiv.Perm.ofSubtype_subtypePerm hp hm]

private theorem fixPairEquiv_apply_tail {k : ℕ} (π : Equiv.Perm (Labels k)) (i : Fin k)
    (b : Fin 2) :
    (fixPairEquiv k π).val (i.succ, b) = ((π (i, b)).1.succ, (π (i, b)).2) := by
  change Equiv.Perm.ofSubtype ((tailEquiv k).permCongr π) (tailEquiv k (i, b)).val =
    (tailEquiv k (π (i, b))).val
  rw [Equiv.Perm.ofSubtype_apply_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]

private def permPartner {k : ℕ} (π : FixAnchor k) : Partner k :=
  ⟨π.val (0, 1), fun h => by
    have := π.val.injective (h.trans π.property.symm)
    exact (by simp : ((0, 1) : Labels (k + 1)) ≠ (0, 0)) this⟩

private def partnerFiberEquiv {k : ℕ} (j : Partner k) :
    FixPair k ≃ {π : FixAnchor k // permPartner π = j} where
  toFun π := ⟨⟨π.val.trans (Equiv.swap (0, 1) j.val), by
    simp only [Equiv.trans_apply, π.property.1, swap_partner_anchor]⟩,
    Subtype.ext (by simp [permPartner, π.property.2])⟩
  invFun π := ⟨π.val.val.trans (Equiv.swap (0, 1) j.val), by
      simp only [Equiv.trans_apply, π.val.property, swap_partner_anchor], by
      have h : π.val.val (0, 1) = j.val := congrArg Subtype.val π.property
      simp only [Equiv.trans_apply, h, Equiv.swap_apply_right]⟩
  left_inv π := Subtype.ext <| Equiv.ext fun x => by simp
  right_inv π := Subtype.ext <| Subtype.ext <| Equiv.ext fun x => by simp

private def anchorPermEquiv (k : ℕ) :
    (Σ _ : Partner k, Equiv.Perm (Labels k)) ≃ FixAnchor k :=
  (Equiv.sigmaCongrRight fun j => (fixPairEquiv k).trans (partnerFiberEquiv j)).trans
    (Equiv.sigmaFiberEquiv permPartner)

private theorem sum_fixed_anchor (k : ℕ) (q : Labels (k + 1) → Labels (k + 1) → ℝ) :
    (∑ π : FixAnchor k, ∏ l : Fin (k + 1), q (π.val (l, 0)) (π.val (l, 1))) =
      ∑ j : Partner k, q (0, 0) j.val *
        ∑ π : Equiv.Perm (Labels k),
          ∏ l : Fin k, q (wickTailAfter j (π (l, 0))).val (wickTailAfter j (π (l, 1))).val := by
  rw [← (anchorPermEquiv k).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  change (∏ l : Fin (k + 1), q
      (Equiv.swap (0, 1) j.val ((fixPairEquiv k π).val (l, 0)))
      (Equiv.swap (0, 1) j.val ((fixPairEquiv k π).val (l, 1)))) = _
  rw [Fin.prod_univ_succ]
  simp only [(fixPairEquiv k π).property.1, (fixPairEquiv k π).property.2, swap_partner_anchor,
    Equiv.swap_apply_left, fixPairEquiv_apply_tail, wickTailAfter_apply]

/-- Grouping permutations according to the preimage of `(0, 0)` reduces the Wick sum
to the permutations that fix `(0, 0)`, with a factor for the number of positions. -/
private theorem sum_wick_pair_products_eq_anchor (k : ℕ)
    (q : (Fin (k + 1) × Fin 2) → (Fin (k + 1) × Fin 2) → ℝ)
    (hq : ∀ i j, q i j = q j i) :
    (∑ π : Equiv.Perm (Fin (k + 1) × Fin 2),
      ∏ l : Fin (k + 1), q (π (l, 0)) (π (l, 1))) =
      (2 * ((k : ℝ) + 1)) *
        ∑ π : {π : Equiv.Perm (Fin (k + 1) × Fin 2) // π (0, 0) = (0, 0)},
          ∏ l : Fin (k + 1), q (π.val (l, 0)) (π.val (l, 1)) := by
  let I := Fin (k + 1) × Fin 2
  let a : I := (0, 0)
  let P (π : Equiv.Perm I) : ℝ := ∏ l : Fin (k + 1), q (π (l, 0)) (π (l, 1))
  change (∑ π : Equiv.Perm I, P π) = _ * ∑ π : {π : Equiv.Perm I // π a = a}, P π.val
  calc
    _ = ∑ pos : I, ∑ π : {π : Equiv.Perm I // π.symm a = pos}, P π.val :=
      (Fintype.sum_fiberwise (fun π : Equiv.Perm I => π.symm a) P).symm
    _ = ∑ _pos : I, ∑ π : {π : Equiv.Perm I // π a = a}, P π.val := by
      apply Finset.sum_congr rfl
      intro pos _
      let swapPair := Equiv.swap (0 : Fin (k + 1)) pos.1
      let swapSide := Equiv.swap (0 : Fin 2) pos.2
      let shift : Equiv.Perm I := Equiv.prodCongr swapPair swapSide
      have hshift : shift a = pos := by
        change (swapPair 0, swapSide 0) = pos
        simp [swapPair, swapSide]
      let e : {π : Equiv.Perm I // π.symm a = pos} ≃ {π : Equiv.Perm I // π a = a} :=
        { toFun := fun π => ⟨shift.trans π.val, by
            change π.val (shift a) = a
            rw [hshift]
            exact (π.val.symm_apply_eq.mp π.property).symm⟩
          invFun := fun π => ⟨shift.symm.trans π.val, by
            change shift (π.val.symm a) = pos
            rw [π.val.symm_apply_eq.mpr π.property.symm, hshift]⟩
          left_inv := fun π => Subtype.ext (by simp [← Equiv.trans_assoc])
          right_inv := fun π => Subtype.ext (by simp [← Equiv.trans_assoc]) }
      refine Fintype.sum_equiv e _ _ (fun π => ?_)
      change P π.val = P (shift.trans π.val)
      symm
      calc
        _ = ∏ l : Fin (k + 1), q (π.val (swapPair l, 0)) (π.val (swapPair l, 1)) := by
          apply Finset.prod_congr rfl
          intro l _
          change q (π.val (swapPair l, swapSide 0)) (π.val (swapPair l, swapSide 1)) = _
          have hside : pos.2 = 0 ∨ pos.2 = 1 := by
            generalize pos.2 = side
            fin_cases side <;> simp
          rcases hside with h | h
          · simp [swapSide, h]
          · simpa [swapSide, h] using hq (π.val (swapPair l, 1)) (π.val (swapPair l, 0))
        _ = _ := Equiv.prod_comp swapPair (fun l => q (π.val (l, 0)) (π.val (l, 1)))
    _ = _ := by simp [I, Nat.cast_add, Nat.cast_one, mul_comm]

/-- The normalized permutation sum over pairings of the Wick insertion labels. -/
def wickSum (k : ℕ) (q : (Fin k × Fin 2) → (Fin k × Fin 2) → ℝ) : ℝ :=
  ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (Fin k × Fin 2),
    ∏ l : Fin k, q (π (l, 0)) (π (l, 1))

/-- Separate the pair containing the anchor and reindex the remaining labels. -/
theorem wickSum_succ (k : ℕ)
    (q : (Fin (k + 1) × Fin 2) → (Fin (k + 1) × Fin 2) → ℝ)
    (hq : ∀ i j, q i j = q j i) :
    wickSum (k + 1) q = ∑ j : {j : Fin (k + 1) × Fin 2 // j ≠ (0, 0)}, q (0, 0) j.val *
      wickSum k (fun x y => q (wickTailAfter j x).val (wickTailAfter j y).val) := by
  let B : ℝ := (2 : ℝ) ^ k * k.factorial
  let C : ℝ := 2 * ((k : ℝ) + 1)
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hnorm : (2 : ℝ) ^ (k + 1) * (k + 1).factorial = C * B := by
    dsimp [C, B]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hmul : (C * B)⁻¹ * C = B⁻¹ := by field_simp
  unfold wickSum
  rw [hnorm, sum_wick_pair_products_eq_anchor k q hq, sum_fixed_anchor k q, ← mul_assoc,
    hmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

@[simp] theorem wickSum_zero (q : (Fin 0 × Fin 2) → (Fin 0 × Fin 2) → ℝ) :
    wickSum 0 q = 1 := by
  simp [wickSum]

/-- The same Wick sum can be evaluated in any order of the insertion labels. -/
theorem wickSum_reindex {k : ℕ} (q : (Fin k × Fin 2) → (Fin k × Fin 2) → ℝ)
    (e : Equiv.Perm (Fin k × Fin 2)) :
    wickSum k (fun x y => q (e x) (e y)) = wickSum k q := by
  let E : Equiv.Perm (Fin k × Fin 2) ≃ Equiv.Perm (Fin k × Fin 2) :=
    { toFun := fun π => π.trans e
      invFun := fun π => π.trans e.symm
      left_inv := fun π => Equiv.ext fun x => by simp
      right_inv := fun π => Equiv.ext fun x => by simp }
  unfold wickSum
  exact congrArg (_ * ·) (E.sum_comp (fun π => ∏ l : Fin k, q (π (l, 0)) (π (l, 1))))

/-- Iterating the one-step spin inequality gives the full Wick bound. Griffiths
nonnegativity keeps each step valid when the residual moment is bounded inductively. -/
theorem HasFreeBoxSpinPairStep.hasFreeBoxWickBound {β : ℝ} (h : HasFreeBoxSpinPairStep β)
    (hβ : 0 ≤ β) : HasFreeBoxWickBound β := by
  intro r k
  let corr (x y : Site) : ℝ :=
    boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y)
  have hsymm (x y : Site) : corr x y = corr y x := by simp only [corr, mul_comm]
  have hnonneg {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r) : 0 ≤ corr x y := by
    have hz (i : Fin 2) : (![x, y] : Fin 2 → Site) i ∈ box r := by
      fin_cases i
      · exact hx
      · exact hy
    simpa only [corr, Fin.prod_univ_two'] using boxTupleMoment_nonneg β hβ r ![x, y] hz
  change ∀ (z : Labels k → Site), (∀ i, z i ∈ box r) →
    boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i)) ≤
      wickSum k (fun i j => corr (z i) (z j))
  induction k with
  | zero =>
      intro z _
      have hZ : 0 < ∑ σ : BoxConfig r, weight β .free σ :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      simp [wickSum, boxExpectation, hZ.ne', Labels]
  | succ k ih =>
      intro z hz
      rw [wickSum_succ k _ (fun i j => hsymm (z i) (z j))]
      refine (h r k z hz).trans (Finset.sum_le_sum fun j _ => ?_)
      have ht (σ : BoxConfig r) :
          (∏ i ∈ (Finset.univ.erase (0, 0)).erase j.val, localSpin .free σ (z i)) =
            ∏ i : Labels k, localSpin .free σ (z (wickTailAfter j i).val) :=
        (prod_wickTailAfter j (fun i => localSpin .free σ (z i))).symm
      simp only [ht]
      exact mul_le_mul_of_nonneg_left
        (ih (fun i => z (wickTailAfter j i).val) (fun i => hz (wickTailAfter j i).val))
        (hnonneg (hz (0, 0)) (hz j.val))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
