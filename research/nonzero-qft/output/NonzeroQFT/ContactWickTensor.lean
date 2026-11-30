module

public import NonzeroQFT.ContactWickMass
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FinCases

/-! Factorization of the mass of a single contact in a product of pairing kernels. -/

@[expose] public section
namespace NonzeroQFT

private theorem sum_weighted_restrict {I Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] (S : Finset I) (q : Y → ℝ) (g : (S → Y) → ℝ) :
    (∑ z : I → Y, g (fun i : S => z i.val) * ∏ i, q (z i)) =
      (∑ y, q y) ^ (Fintype.card I - S.card) * ∑ z : S → Y, g z * ∏ i, q (z i) := by
  classical
  let T := {i : I // i ∉ S}
  let e : (I → Y) ≃ (S → Y) × (T → Y) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Y)
  have hT : (∑ w : T → Y, ∏ i, q (w i)) = (∑ y, q y) ^ (Fintype.card I - S.card) := by
    rw [← Fintype.prod_sum (fun (_ : T) y => q y), Finset.prod_const, Finset.card_univ]
    congr 1
    have hc := Fintype.card_subtype_compl (· ∈ S)
    simpa only [Fintype.card_coe] using hc
  calc
    _ = ∑ p : (S → Y) × (T → Y), (g p.1 * ∏ i, q (p.1 i)) * ∏ i, q (p.2 i) := by
      apply Fintype.sum_equiv e
      intro z
      change g (fun i : S => z i.val) * (∏ i, q (z i)) =
        (g (fun i : S => z i.val) * ∏ i : S, q (z i.val)) * ∏ i : T, q (z i.val)
      rw [mul_assoc]
      congr 1
      calc
        _ = (∏ i ∈ S, q (z i)) * ∏ i ∈ Sᶜ, q (z i) :=
          (Finset.prod_mul_prod_compl S (fun i => q (z i))).symm
        _ = _ := congrArg₂ (· * ·)
          (Finset.prod_coe_sort S (fun i => q (z i))).symm
          (Finset.prod_subtype (p := fun i => i ∉ S) Sᶜ
            (fun _ => Finset.mem_compl) (fun i => q (z i)))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hT]
      rw [← Finset.sum_mul, mul_comm]

private theorem sum_weighted_embedding {I Y J : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] [Fintype J] [DecidableEq J] (e : J ↪ I) (q : Y → ℝ)
    (g : (J → Y) → ℝ) :
    (∑ z : I → Y, g (fun j => z (e j)) * ∏ i, q (z i)) =
      (∑ y, q y) ^ (Fintype.card I - Fintype.card J) *
        ∑ z : J → Y, g z * ∏ j, q (z j) := by
  classical
  let S := Finset.univ.map e
  let d : J ≃ S :=
    (Equiv.subtypeUnivEquiv (fun j : J => Finset.mem_univ j)).symm.trans
      (Finset.equivMap e Finset.univ)
  let gS : (S → Y) → ℝ := fun z => g (fun j => z (d j))
  have hcard : S.card = Fintype.card J := by simp [S]
  calc
    _ = (∑ y, q y) ^ (Fintype.card I - S.card) *
        ∑ z : S → Y, gS z * ∏ i, q (z i) := sum_weighted_restrict S q gS
    _ = _ := by
      rw [hcard]
      congr 1
      apply Fintype.sum_equiv (Equiv.arrowCongr d.symm (Equiv.refl Y))
      intro z
      change g (fun j => z (d j)) * (∏ i : S, q (z i)) =
        g (fun j => z (d j)) * ∏ j : J, q (z (d j))
      exact congrArg (g (fun j => z (d j)) * ·) (d.prod_comp (fun i => q (z i))).symm

private theorem sum_weighted_embedding_ite {I Y J : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] [Fintype J] [DecidableEq J] (e : J ↪ I) (q : Y → ℝ)
    (p : (J → Y) → Prop) [hp : DecidablePred p] :
    (∑ z : I → Y, if p (fun j => z (e j)) then ∏ i, q (z i) else 0) =
      (∑ y, q y) ^ (Fintype.card I - Fintype.card J) *
        ∑ z : J → Y, if p z then ∏ j, q (z j) else 0 := by
  let g (z : J → Y) : ℝ := if p z then 1 else 0
  have hg (z : J → Y) (m : ℝ) : g z * m = if p z then m else 0 := by
    by_cases h : p z <;> simp [g, h]
  simpa only [hg] using sum_weighted_embedding e q g

private def orientPair {V : Type*} (s : Fin 2) : (V × V) ≃ (V × V) :=
  if s = 0 then Equiv.refl _ else Equiv.prodComm _ _

private theorem orientPair_apply {V : Type*} (s : Fin 2) (z : Fin 2 → V) :
    (orientPair s (finTwoArrowEquiv V z)).1 = z s := by
  fin_cases s <;> rfl

private theorem orientPair_other {V : Type*} (xy : V × V) {s t : Fin 2} (h : s ≠ t) :
    (orientPair t xy).1 = (orientPair s xy).2 := by
  fin_cases s <;> fin_cases t <;> first | contradiction | rfl

private theorem orientPair_kernel {V : Type*} {q : V → V → ℝ}
    (hsymm : ∀ x y, q x y = q y x) (s : Fin 2) (xy : V × V) :
    q (orientPair s xy).1 (orientPair s xy).2 = q xy.1 xy.2 := by
  fin_cases s
  · rfl
  · exact hsymm _ _

private theorem sum_samePair {V : Type*} [Fintype V] (q : V → V → ℝ)
    (hsymm : ∀ x y, q x y = q y x) (near : V → V → Prop) [DecidableRel near]
    {s t : Fin 2} (hst : s ≠ t) :
    (∑ xy : V × V, if near (orientPair s xy).1 (orientPair t xy).1 then q xy.1 xy.2 else 0) =
      samePairMass q near := by
  calc
    _ = ∑ xy : V × V, if near (orientPair s xy).1 (orientPair s xy).2 then
      q (orientPair s xy).1 (orientPair s xy).2 else 0 := by
        simp_rw [orientPair_other _ hst, orientPair_kernel hsymm]
    _ = ∑ xy : V × V, if near xy.1 xy.2 then q xy.1 xy.2 else 0 :=
      (orientPair s).sum_comp (fun xy => if near xy.1 xy.2 then q xy.1 xy.2 else 0)
    _ = samePairMass q near := by
      rw [Fintype.sum_prod_type, samePairMass]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : near x y <;> simp [h]

private theorem sum_crossPair {V : Type*} [Fintype V] (q : V → V → ℝ)
    (hsymm : ∀ x y, q x y = q y x) (near : V → V → Prop) [DecidableRel near]
    (s t : Fin 2) :
    (∑ xy : (V × V) × (V × V),
      if near (orientPair s xy.1).1 (orientPair t xy.2).1 then
        q xy.1.1 xy.1.2 * q xy.2.1 xy.2.2 else 0) = crossPairMass q near := by
  let e : (V × V) × (V × V) ≃ (V × V) × (V × V) := Equiv.prodCongr (orientPair s) (orientPair t)
  let f (xy : (V × V) × (V × V)) : ℝ :=
    if near xy.1.1 xy.2.1 then q xy.1.1 xy.1.2 * q xy.2.1 xy.2.2 else 0
  calc
    _ = ∑ xy, f (e xy) := by
      simp only [e, f, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, orientPair_kernel hsymm]
    _ = ∑ xy, f xy := e.sum_comp f
    _ = crossPairMass q near := by
      simp only [f, crossPairMass, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : near x u
      · simp only [h, ite_true]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
      · simp [h]

private theorem sum_oriented_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → V → ℝ) (near : V → V → Prop) [DecidableRel near]
    {k : ℕ} (a b : Fin k × Fin 2) :
    (∑ z : Fin k × Fin 2 → V, if near (z a) (z b) then
      ∏ i : Fin k, q (z (i, 0)) (z (i, 1)) else 0) =
    ∑ z : Fin k → V × V, if near (orientPair a.2 (z a.1)).1 (orientPair b.2 (z b.1)).1 then
      ∏ i : Fin k, q (z i).1 (z i).2 else 0 := by
  let e : (Fin k × Fin 2 → V) ≃ (Fin k → V × V) :=
    (Equiv.curry (Fin k) (Fin 2) V).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv V)
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have he (i : Fin k) (s : Fin 2) : (orientPair s (e z i)).1 = z (i, s) :=
    orientPair_apply s (fun t => z (i, t))
  rw [he a.1 a.2, he b.1 b.2]
  rfl

/-- A fixed contact between distinct labels contributes at most the larger of the two local
contact masses, multiplied by a bound for all unrestricted pairs. -/
theorem sum_near_pair_products_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → V → ℝ) (hq : ∀ x y, 0 ≤ q x y) (hsymm : ∀ x y, q x y = q y x)
    (near : V → V → Prop) [DecidableRel near] {k : ℕ} {a b : Fin k × Fin 2} (hab : a ≠ b) :
    (∑ z : Fin k × Fin 2 → V, if near (z a) (z b) then
      ∏ i : Fin k, q (z (i, 0)) (z (i, 1)) else 0) ≤
    max (samePairMass q near) (crossPairMass q near) * (max 1 (pairMass q)) ^ k := by
  rw [sum_oriented_pairs]
  let Q (xy : V × V) : ℝ := q xy.1 xy.2
  change (∑ z : Fin k → V × V,
      if near (orientPair a.2 (z a.1)).1 (orientPair b.2 (z b.1)).1 then ∏ i, Q (z i) else 0) ≤ _
  have hQ : (∑ xy, Q xy) = pairMass q := by rw [Fintype.sum_prod_type]; rfl
  have hP : 0 ≤ pairMass q :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hq x y
  have hA : 0 ≤ samePairMass q near := by
    unfold samePairMass
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split
    · exact hq x y
    · exact le_rfl
  have hbnd (d : ℕ) (M : ℝ) (hM : M ≤ max (samePairMass q near) (crossPairMass q near)) :
      (pairMass q) ^ (k - d) * M ≤
        max (samePairMass q near) (crossPairMass q near) * (max 1 (pairMass q)) ^ k := by
    calc
      _ ≤ (pairMass q) ^ (k - d) * max (samePairMass q near) (crossPairMass q near) :=
        mul_le_mul_of_nonneg_left hM (pow_nonneg hP _)
      _ = _ * (pairMass q) ^ (k - d) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hP (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)))
        (hA.trans (le_max_left _ _))
  by_cases hblock : a.1 = b.1
  · have hend : a.2 ≠ b.2 := fun h => hab (Prod.ext hblock h)
    let pick : Fin 1 ↪ Fin k := ⟨fun _ => a.1, fun {_ _} _ => Subsingleton.elim _ _⟩
    have hpick : pick 0 = a.1 := rfl
    have hselect := sum_weighted_embedding_ite pick Q
      (fun z => near (orientPair a.2 (z 0)).1 (orientPair b.2 (z 0)).1) (hp := fun _ => inferInstance)
    dsimp only at hselect
    simp only [hpick, Fintype.card_fin, Fin.prod_univ_one, hQ] at hselect
    have hlocal : (∑ z : Fin 1 → V × V, if near (orientPair a.2 (z 0)).1
        (orientPair b.2 (z 0)).1 then Q (z 0) else 0) = samePairMass q near := by
      let f (xy : V × V) : ℝ :=
        if near (orientPair a.2 xy).1 (orientPair b.2 xy).1 then Q xy else 0
      exact ((Equiv.funUnique (Fin 1) (V × V)).sum_comp f).trans (sum_samePair q hsymm near hend)
    rw [← hblock, hselect, hlocal]
    exact hbnd 1 _ (le_max_left _ _)
  · let pick := Function.Embedding.embFinTwo hblock
    have hselect := sum_weighted_embedding_ite pick Q
      (fun z => near (orientPair a.2 (z 0)).1 (orientPair b.2 (z 1)).1) (hp := fun _ => inferInstance)
    dsimp only at hselect
    simp only [pick, Function.Embedding.embFinTwo_apply_zero, Function.Embedding.embFinTwo_apply_one,
      Fintype.card_fin, Fin.prod_univ_two, hQ] at hselect
    have hlocal : (∑ z : Fin 2 → V × V, if near (orientPair a.2 (z 0)).1
        (orientPair b.2 (z 1)).1 then Q (z 0) * Q (z 1) else 0) = crossPairMass q near := by
      let f (xy : (V × V) × (V × V)) : ℝ :=
        if near (orientPair a.2 xy.1).1 (orientPair b.2 xy.2).1 then Q xy.1 * Q xy.2 else 0
      exact ((finTwoArrowEquiv (V × V)).sum_comp f).trans (sum_crossPair q hsymm near a.2 b.2)
    refine le_trans ?_ (hbnd 2 _ (le_max_right _ _))
    rw [← hlocal]
    exact le_of_eq hselect

end NonzeroQFT
