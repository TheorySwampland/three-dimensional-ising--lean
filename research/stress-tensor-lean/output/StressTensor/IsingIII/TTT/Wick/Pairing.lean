module

public import StressTensor.IsingIII.TTT.Wick.Green

/-! Pairings of two real scalar legs per vertex. Normal ordering forbids
the partner of a leg from lying at the same vertex. -/

@[expose] public section
namespace StressTensor.IsingIII.TTT.Wick

/-- A Wick pairing has two labelled legs at each vertex. The involution
records both directions of each edge. -/
structure Pairing (n : ℕ) where
  partner : Fin n × Bool → Fin n × Bool
  involutive : Function.Involutive partner
  cross : ∀ x, (partner x).1 ≠ x.1

@[ext] theorem Pairing.ext {n : ℕ} {P Q : Pairing n}
    (h : ∀ x, P.partner x = Q.partner x) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext h

private theorem opposite {n : ℕ} (P : Pairing n) (i : Fin n)
    (h : (P.partner (i, false)).1 = (P.partner (i, true)).1) :
    (P.partner (i, true)).2 = !(P.partner (i, false)).2 := by
  apply Bool.eq_not_of_ne
  intro he
  have h' := P.involutive.injective (Prod.ext h he.symm)
  simp at h'

/-- In the two-vertex case the mate of the first leg specifies the
bijection between the two sets of legs. -/
def pairOf (s : Bool) : Pairing 2 where
  partner x := (x.1 + 1, x.2 ^^ s)
  involutive := by
    rintro ⟨i, b⟩
    fin_cases i <;> cases b <;> cases s <;> rfl
  cross := by
    rintro ⟨i, b⟩
    change i + 1 ≠ i
    fin_cases i <;> decide

theorem Pairing.from_zero (P : Pairing 2) (b : Bool) :
    P.partner (0, b) = (1, b ^^ (P.partner (0, false)).2) := by
  have hv (t : Bool) : (P.partner (0, t)).1 = 1 := by
    have h : (P.partner (0, t)).1 ≠ 0 := P.cross _
    omega
  refine Prod.ext (hv b) ?_
  cases b
  · exact (Bool.false_xor _).symm
  · rw [Prod.snd, Bool.true_xor]
    exact opposite P 0 ((hv false).trans (hv true).symm)

theorem Pairing.from_one (P : Pairing 2) (b : Bool) :
    P.partner (1, b) = (0, b ^^ (P.partner (0, false)).2) := by
  have h := P.involutive (0, b ^^ (P.partner (0, false)).2)
  rw [P.from_zero, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h
  exact h

def pairEquiv : Pairing 2 ≃ Bool where
  toFun P := (P.partner (0, false)).2
  invFun := pairOf
  left_inv P := by
    apply Pairing.ext
    rintro ⟨i, b⟩
    fin_cases i
    · exact (P.from_zero b).symm
    · exact (P.from_one b).symm
  right_inv s := Bool.false_xor s

instance : Fintype (Pairing 2) := Fintype.ofEquiv Bool pairEquiv.symm

theorem card_two : Fintype.card (Pairing 2) = 2 :=
  (Fintype.card_congr pairEquiv).trans Fintype.card_bool

theorem sum_two {M : Type*} [AddCommMonoid M] (f : Bool → M) :
    (∑ P : Pairing 2, f (pairEquiv P)) = ∑ s : Bool, f s :=
  pairEquiv.sum_comp f

private theorem third :
    ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧
      ∀ l : Fin 3, l ≠ k → l = i ∨ l = j := by decide

/-- A double edge would exhaust both adjacent vertices and leave the
third vertex with no possible partner. -/
theorem Pairing.distinct_targets (P : Pairing 3) (i : Fin 3) :
    (P.partner (i, false)).1 ≠ (P.partner (i, true)).1 := by
  intro h
  let j := (P.partner (i, false)).1
  have hji : j ≠ i := P.cross _
  have hij (s : Bool) : (P.partner (i, s)).1 = j := by
    cases s
    · rfl
    · exact h.symm
  have hrev (s : Bool) : (P.partner (j, s)).1 = i := by
    obtain ⟨t, ht⟩ : ∃ t : Bool, (P.partner (i, t)).2 = s := by
      by_cases e : (P.partner (i, false)).2 = s
      · exact ⟨false, e⟩
      · exact ⟨true, (opposite P i h).trans (Bool.eq_not_of_ne (Ne.symm e)).symm⟩
    have e : P.partner (i, t) = (j, s) := Prod.ext (hij t) ht
    rw [← e, P.involutive]
  obtain ⟨k, hki, hkj, hk⟩ := third i j hji.symm
  have hne : (P.partner (k, false)).1 ≠ k := P.cross _
  have he : (P.partner (P.partner (k, false))).1 = k := congrArg Prod.fst (P.involutive _)
  generalize P.partner (k, false) = z at hne he
  obtain ⟨l, s⟩ := z
  rcases hk l hne with rfl | rfl
  · exact hkj (he.symm.trans (hij s))
  · exact hki (he.symm.trans (hrev s))

/-- At vertex i choose the leg paired with the next vertex in cyclic order. -/
def Pairing.out (P : Pairing 3) (i : Fin 3) : Bool :=
  decide ((P.partner (i, true)).1 = i + 1)

private theorem next_target :
    ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k → k ≠ i + 1 → j = i + 1 := by decide

private theorem forward_vertex (P : Pairing 3) (i : Fin 3) :
    (P.partner (i, P.out i)).1 = i + 1 := by
  unfold Pairing.out
  by_cases h : (P.partner (i, true)).1 = i + 1
  · rw [decide_eq_true h]
    exact h
  · rw [decide_eq_false h]
    exact next_target i _ _ (P.cross _) (P.cross _) (P.distinct_targets i) h

/-- Following the outgoing leg reaches the incoming leg at the next vertex. -/
theorem Pairing.forward (P : Pairing 3) (i : Fin 3) :
    P.partner (i, P.out i) = (i + 1, !(P.out (i + 1))) := by
  refine Prod.ext (forward_vertex P i) (Bool.eq_not_of_ne ?_)
  intro he
  have he' : P.partner (i, P.out i) = (i + 1, P.out (i + 1)) := Prod.ext (forward_vertex P i) he
  have h := P.involutive (i, P.out i)
  rw [he'] at h
  have hnext := forward_vertex P (i + 1)
  rw [h] at hnext
  exact (by decide : ∀ j : Fin 3, j ≠ j + 1 + 1) i hnext

theorem Pairing.backward (P : Pairing 3) (i : Fin 3) :
    P.partner (i + 1, !(P.out (i + 1))) = (i, P.out i) := by
  rw [← P.forward, P.involutive]

theorem Pairing.incoming (P : Pairing 3) (i : Fin 3) :
    P.partner (i, !(P.out i)) = (i - 1, P.out (i - 1)) := by
  simpa only [sub_add_cancel] using P.backward (i - 1)

/-- Join each chosen leg to the complementary leg at the next vertex. -/
def triangleOf (s : Fin 3 → Bool) : Pairing 3 where
  partner x := if x.2 = s x.1 then (x.1 + 1, !(s (x.1 + 1))) else (x.1 - 1, s (x.1 - 1))
  involutive := by
    rintro ⟨i, b⟩
    by_cases hb : b = s i
    · simp [hb]
    · simp [Bool.eq_not_of_ne hb]
  cross := by
    rintro ⟨i, b⟩
    dsimp only
    split
    · exact (by decide : ∀ j : Fin 3, j + 1 ≠ j) i
    · exact (by decide : ∀ j : Fin 3, j - 1 ≠ j) i

theorem out_triangleOf (s : Fin 3 → Bool) : (triangleOf s).out = s := by
  funext i
  have h : i - 1 ≠ i + 1 := (by decide : ∀ j : Fin 3, j - 1 ≠ j + 1) i
  cases e : s i <;> simp [Pairing.out, triangleOf, e, h]

theorem triangleOf_out (P : Pairing 3) : triangleOf P.out = P := by
  apply Pairing.ext
  rintro ⟨i, b⟩
  by_cases h : b = P.out i
  · simp [triangleOf, h, P.forward]
  · simp [triangleOf, Bool.eq_not_of_ne h, P.incoming]

/-- Every legal triangle is determined by the three independent out-legs. -/
def triangleEquiv : Pairing 3 ≃ (Fin 3 → Bool) where
  toFun := Pairing.out
  invFun := triangleOf
  left_inv := triangleOf_out
  right_inv := out_triangleOf

instance : Fintype (Pairing 3) := Fintype.ofEquiv (Fin 3 → Bool) triangleEquiv.symm

theorem card_three : Fintype.card (Pairing 3) = 8 := by
  rw [Fintype.card_congr triangleEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

theorem sum_three {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    (∑ P : Pairing 3, f (triangleEquiv P)) = ∑ s : Fin 3 → Bool, f s :=
  triangleEquiv.sum_comp f

end StressTensor.IsingIII.TTT.Wick
end
