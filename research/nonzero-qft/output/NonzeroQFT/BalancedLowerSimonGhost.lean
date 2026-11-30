module

public import NonzeroQFT.GriffithsBox

/-! The finite plus-boundary box as a zero-field model with a ghost vertex.
Each lattice bond has its own label, including parallel edges to the ghost. -/

public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

private def positiveStartBonds (r : ℕ) : Finset BoxBond :=
  box r ×ˢ (Finset.univ : Finset (Fin 3))

private def moveBondStartBack (b : BoxBond) : BoxBond :=
  (b.1 - Pi.single b.2 1, b.2)

private theorem moveBondStartBack_injective : Function.Injective moveBondStartBack := by
  have hleft : Function.LeftInverse (fun b => (boxBondTarget b, b.2)) moveBondStartBack := by
    intro b
    simp [boxBondTarget, moveBondStartBack]
  exact hleft.injective

private def negativeCrossings (r : ℕ) : Finset BoxBond :=
  ((positiveStartBonds r).filter (fun b => (moveBondStartBack b).1 ∉ box r)).image moveBondStartBack

/-- All nearest-neighbor bonds with at least one endpoint in the box, with positive orientation. -/
def plusGhostBonds (r : ℕ) : Finset BoxBond := positiveStartBonds r ∪ negativeCrossings r

private theorem mem_negativeCrossings {r : ℕ} {b : BoxBond} :
    b ∈ negativeCrossings r ↔ b.1 ∉ box r ∧ boxBondTarget b ∈ box r := by
  constructor
  · intro hb
    obtain ⟨⟨x, j⟩, hm, rfl⟩ := Finset.mem_image.mp hb
    simpa [moveBondStartBack, boxBondTarget, positiveStartBonds, and_comm] using
      (Finset.mem_filter.mp hm)
  · rintro ⟨hx, hy⟩
    refine Finset.mem_image.mpr ⟨(boxBondTarget b, b.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, ?_⟩
      simpa only [moveBondStartBack, boxBondTarget, add_sub_cancel_right] using hx
    · simp [moveBondStartBack, boxBondTarget]

theorem mem_plusGhostBonds {r : ℕ} {b : BoxBond} :
    b ∈ plusGhostBonds r ↔ b.1 ∈ box r ∨ boxBondTarget b ∈ box r := by
  simp only [plusGhostBonds, Finset.mem_union, positiveStartBonds, Finset.mem_product,
    Finset.mem_univ, and_true, mem_negativeCrossings]
  tauto

/-- The comparator's plus-boundary exponent sums precisely the oriented bonds touching the box. -/
theorem plus_weight_eq_ghostBonds {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .plus σ = Real.exp (β * ∑ b ∈ plusGhostBonds r,
      localSpin .plus σ b.1 * localSpin .plus σ (boxBondTarget b)) := by
  let s := localSpin .plus σ
  change Real.exp (β * ∑ x : ↥(box r), s x * ∑ j : Fin 3,
    (s (x.val + Pi.single j 1) +
      (if x.val - Pi.single j 1 ∈ box r then 0 else s (x.val - Pi.single j 1)))) = _
  apply congrArg (fun y : ℝ => Real.exp (β * y))
  have hdisjoint : Disjoint (positiveStartBonds r) (negativeCrossings r) := by
    rw [Finset.disjoint_left]
    intro b hb hp
    exact (mem_negativeCrossings.mp hp).1 (Finset.mem_product.mp hb).1
  rw [plusGhostBonds, Finset.sum_union hdisjoint, negativeCrossings,
    Finset.sum_image (fun _ _ _ _ h => moveBondStartBack_injective h), Finset.sum_filter]
  simp only [positiveStartBonds, Finset.sum_product]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property)
    (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) ?_
  intro x _
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [moveBondStartBack, boxBondTarget, sub_add_cancel]
  by_cases hx : x.val - Pi.single j (1 : ℤ) ∈ box r <;> simp [hx, s, mul_add, mul_comm]

/-- Map exterior sites to the common ghost vertex. -/
def ghostVertex (r : ℕ) (x : Site) : Option ↥(box r) :=
  if hx : x ∈ box r then some ⟨x, hx⟩ else none

@[simp] theorem ghostVertex_of_mem {r : ℕ} {x : Site} (hx : x ∈ box r) :
    ghostVertex r x = some ⟨x, hx⟩ := dite_eq_left hx

@[simp] theorem ghostVertex_of_not_mem {r : ℕ} {x : Site} (hx : x ∉ box r) :
    ghostVertex r x = none := dite_eq_right hx

/-- Lower endpoint of a positively oriented bond in the ghost graph. -/
@[expose] def ghostLeft (r : ℕ) (b : BoxBond) : Option ↥(box r) := ghostVertex r b.1

/-- Upper endpoint of a positively oriented bond in the ghost graph. -/
@[expose] def ghostRight (r : ℕ) (b : BoxBond) : Option ↥(box r) := ghostVertex r (boxBondTarget b)

/-- Exponents for the pair interaction of a ghost-graph edge. -/
@[expose] def ghostTerm (r : ℕ) (b : BoxBond) : Option ↥(box r) → ℕ :=
  Pi.single (ghostLeft r b) 1 + Pi.single (ghostRight r b) 1

namespace FiniteSpin

private theorem monomial_single_ghost {V : Type*} [Fintype V] [DecidableEq V]
    (σ : V → Bool) (v : V) : monomial (Pi.single v 1) σ = sign (σ v) := by
  unfold monomial
  rw [Finset.prod_eq_single v]
  · simp
  · intro w _ hw
    simp [Pi.single_eq_of_ne hw]
  · simp

/-- The pair monomial is the product of the two signs, with repeats allowed. -/
theorem monomial_pair_eq_sign_mul_sign {V : Type*} [Fintype V] [DecidableEq V]
    (σ : V → Bool) (v w : V) : monomial (Pi.single v 1 + Pi.single w 1) σ =
      sign (σ v) * sign (σ w) := by
  rw [monomial_add, monomial_single_ghost, monomial_single_ghost]

private def normalizeGhost {V : Type*} (σ : Option V → Bool) (v : V) : Bool :=
  if σ none then σ (some v) else !σ (some v)

private def ghostConfigEquiv {V : Type*} : (Option V → Bool) ≃ Bool × (V → Bool) where
  toFun σ := (σ none, normalizeGhost σ)
  invFun p := fun v => v.elim p.1 (fun w => if p.1 then p.2 w else !p.2 w)
  left_inv σ := by
    funext v
    cases v with
    | none => rfl
    | some v => cases h : σ none <;> simp [normalizeGhost, h]
  right_inv p := by
    obtain ⟨b, σ⟩ := p
    apply Prod.ext
    · rfl
    · funext v
      cases b <;> simp [normalizeGhost]

private theorem sum_normalizeGhost {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Bool) → ℝ) :
    (∑ σ : Option V → Bool, f (normalizeGhost σ)) = 2 * ∑ τ : V → Bool, f τ := by
  calc
    _ = ∑ p : Bool × (V → Bool), f p.2 :=
      Fintype.sum_equiv ghostConfigEquiv _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]

private theorem sign_ghost_eq {V : Type*} (σ : Option V → Bool) (v : Option V) :
    sign (σ v) = sign (σ none) * v.elim 1 (fun w => sign (normalizeGhost σ w)) := by
  cases v with
  | none => simp
  | some v => cases h : σ none <;> cases hv : σ (some v) <;> norm_num [normalizeGhost, sign, h, hv]

private theorem ghost_sign_mul_ghost_sign {V : Type*} (σ : Option V → Bool) (v w : Option V) :
    sign (σ v) * sign (σ w) =
      v.elim 1 (fun x => sign (normalizeGhost σ x)) *
        w.elim 1 (fun x => sign (normalizeGhost σ x)) := by
  rw [sign_ghost_eq σ v, sign_ghost_eq σ w]
  have h : sign (σ none) * sign (σ none) = 1 := by
    cases σ none <;> norm_num [sign]
  rw [mul_mul_mul_comm, h, one_mul]

end FiniteSpin

private theorem normalizedGhost_eq_localSpin {r : ℕ} (σ : Option ↥(box r) → Bool) (x : Site) :
    (ghostVertex r x).elim 1 (fun v => FiniteSpin.sign (FiniteSpin.normalizeGhost σ v)) =
      localSpin .plus (FiniteSpin.normalizeGhost σ) x := by
  by_cases hx : x ∈ box r <;> simp [hx, localSpin, FiniteSpin.sign]

private theorem boltzmann_plusGhostBonds {r : ℕ} (β : ℝ) (σ : Option ↥(box r) → Bool) :
    FiniteSpin.boltzmann (plusGhostBonds r) (ghostTerm r) (fun _ => β) σ =
      weight β .plus (FiniteSpin.normalizeGhost σ) := by
  rw [plus_weight_eq_ghostBonds, FiniteSpin.boltzmann, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simp only [ghostTerm, FiniteSpin.monomial_pair_eq_sign_mul_sign,
    FiniteSpin.ghost_sign_mul_ghost_sign, ghostLeft, ghostRight, normalizedGhost_eq_localSpin]

/-- A plus-boundary magnetization equals the pair correlation with the ghost spin. -/
theorem expectation_plusGhostBonds_eq (β : ℝ) {r : ℕ} {x : Site} (hx : x ∈ box r) :
    FiniteSpin.expectation (plusGhostBonds r) (ghostTerm r) (fun _ => β)
      (Pi.single (some ⟨x, hx⟩) 1 + Pi.single none 1) =
        boxExpectation r β .plus (fun σ => localSpin .plus σ x) := by
  have hobs (σ : Option ↥(box r) → Bool) :
      FiniteSpin.monomial (Pi.single (some ⟨x, hx⟩) 1 + Pi.single none 1) σ =
        localSpin .plus (FiniteSpin.normalizeGhost σ) x := by
    rw [FiniteSpin.monomial_pair_eq_sign_mul_sign, FiniteSpin.ghost_sign_mul_ghost_sign]
    simp [localSpin, hx, FiniteSpin.sign]
  unfold FiniteSpin.expectation FiniteSpin.numerator boxExpectation
  simp_rw [boltzmann_plusGhostBonds, hobs, FiniteSpin.monomial_zero, mul_one]
  simp_rw [mul_comm (weight β .plus _)]
  rw [FiniteSpin.sum_normalizeGhost (fun σ => localSpin .plus σ x * weight β .plus σ),
    FiniteSpin.sum_normalizeGhost (weight (r := r) β .plus), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The vertices of the inner box, inside the larger ghost graph. -/
def ghostInnerVertices (n R : ℕ) (d : Site) : Finset (Option ↥(box R)) := by
  classical
  exact Finset.univ.filter fun v => v.elim False (fun x => x.val - d ∈ box n)

@[simp] theorem ghost_none_not_mem_innerVertices (n R : ℕ) (d : Site) :
    none ∉ ghostInnerVertices n R d := by simp [ghostInnerVertices]

@[simp] theorem ghost_some_mem_innerVertices {n R : ℕ} {d : Site} {x : ↥(box R)} :
    some x ∈ ghostInnerVertices n R d ↔ x.val - d ∈ box n := by simp [ghostInnerVertices]

theorem ghostVertex_mem_innerVertices {n R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) (x : Site) :
    ghostVertex R x ∈ ghostInnerVertices n R d ↔ x - d ∈ box n := by
  by_cases hx : x ∈ box R
  · simp [hx]
  · have hdiff : x - d ∉ box n := fun h => hx (by simpa using hMap _ h)
    simp [hx, hdiff]

/-- The induced inner interaction in the larger ghost graph. -/
@[expose] def ghostInnerBonds (n R : ℕ) (d : Site) : Finset BoxBond :=
  (plusGhostBonds R).filter fun b =>
    ghostLeft R b ∈ ghostInnerVertices n R d ∧ ghostRight R b ∈ ghostInnerVertices n R d

private def shiftGhostBond (d : Site) : BoxBond ↪ BoxBond :=
  (Equiv.prodCongr (Equiv.addRight d) (Equiv.refl (Fin 3))).toEmbedding

private theorem shiftGhostBond_left (d : Site) (b : BoxBond) :
    (shiftGhostBond d b).1 = b.1 + d := rfl

private theorem shiftGhostBond_right (d : Site) (b : BoxBond) :
    boxBondTarget (shiftGhostBond d b) = boxBondTarget b + d := by
  change b.1 + d + Pi.single b.2 1 = b.1 + Pi.single b.2 1 + d
  ac_rfl

private theorem ghostInnerBonds_eq_map {n R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) :
    ghostInnerBonds n R d = (boxBonds n).map (shiftGhostBond d) := by
  ext b
  simp only [ghostInnerBonds, Finset.mem_filter, ghostLeft, ghostRight,
    ghostVertex_mem_innerVertices hMap]
  constructor
  · rintro ⟨_, hx, hy⟩
    let a : BoxBond := (b.1 - d, b.2)
    refine Finset.mem_map.mpr ⟨a, mem_boxBonds.mpr ⟨hx, ?_⟩, ?_⟩
    · have ht : boxBondTarget a = boxBondTarget b - d := by
        change b.1 - d + Pi.single b.2 1 = b.1 + Pi.single b.2 1 - d
        abel
      rwa [ht]
    · exact Prod.ext (sub_add_cancel b.1 d) rfl
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨hx, hy⟩ := mem_boxBonds.mp ha
    simp only [shiftGhostBond_left, shiftGhostBond_right, add_sub_cancel_right]
    exact ⟨mem_plusGhostBonds.mpr (Or.inl (hMap _ hx)), hx, hy⟩

private def shiftGhostSite {n R : ℕ} (d : Site) (hMap : ∀ x ∈ box n, x + d ∈ box R) :
    ↥(box n) ↪ Option ↥(box R) where
  toFun x := some ⟨x.val + d, hMap x.val x.property⟩
  inj' _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val (Option.some.inj h)))

private theorem ghostPair_shift {n R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) {x y : Site}
    (hx : x ∈ box n) (hy : y ∈ box n) (σ : Option ↥(box R) → Bool) :
    FiniteSpin.monomial (Pi.single (ghostVertex R (x + d)) 1 +
        Pi.single (ghostVertex R (y + d)) 1) σ =
      FiniteSpin.monomial
        (Pi.single (⟨x, hx⟩ : ↥(box n)) 1 + Pi.single ⟨y, hy⟩ 1)
        (σ ∘ shiftGhostSite d hMap) := by
  simp only [FiniteSpin.monomial_pair_eq_sign_mul_sign,
    ghostVertex_of_mem (hMap _ hx), ghostVertex_of_mem (hMap _ hy)]
  rfl

private theorem boltzmann_ghostInnerBonds {n R : ℕ} {d : Site} (β : ℝ)
    (hMap : ∀ x ∈ box n, x + d ∈ box R) (σ : Option ↥(box R) → Bool) :
    FiniteSpin.boltzmann (ghostInnerBonds n R d) (ghostTerm R) (fun _ => β) σ =
      FiniteSpin.boltzmann (boxBonds n) (bondExponents n) (fun _ => β)
        (σ ∘ shiftGhostSite d hMap) := by
  rw [ghostInnerBonds_eq_map hMap, FiniteSpin.boltzmann, FiniteSpin.boltzmann, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [ghostTerm, ghostLeft, ghostRight, shiftGhostBond_left, shiftGhostBond_right,
    bondExponents_eq_pair hb, ghostPair_shift hMap (mem_boxBonds.mp hb).1 (mem_boxBonds.mp hb).2]

/-- Restricting the ghost graph to the induced translated inner box gives the free-box pair
function, with all remaining larger-box spins and the ghost summed out. -/
theorem expectation_ghostInnerBonds_eq (β : ℝ) {n R : ℕ} {d x y : Site}
    (hMap : ∀ z ∈ box n, z + d ∈ box R) (hx : x ∈ box n) (hy : y ∈ box n) :
    FiniteSpin.expectation (ghostInnerBonds n R d) (ghostTerm R) (fun _ => β)
      (Pi.single (ghostVertex R (x + d)) 1 + Pi.single (ghostVertex R (y + d)) 1) =
        boxExpectation n β .free (fun σ => localSpin .free σ x * localSpin .free σ y) := by
  let p : ↥(box n) → ℕ := Pi.single ⟨x, hx⟩ 1 + Pi.single ⟨y, hy⟩ 1
  have hobs (σ : BoxConfig n) :
      FiniteSpin.monomial p σ = localSpin .free σ x * localSpin .free σ y := by
    simp [p, FiniteSpin.monomial_pair_eq_sign_mul_sign, localSpin, hx, hy, FiniteSpin.sign]
  rw [← expectation_boxBonds_eq β p _ hobs]
  unfold FiniteSpin.expectation FiniteSpin.numerator
  simp_rw [boltzmann_ghostInnerBonds β hMap, ghostPair_shift hMap hx hy,
    FiniteSpin.monomial_zero, mul_one]
  let embed := shiftGhostSite d hMap
  let F (σ : BoxConfig n) := FiniteSpin.boltzmann (boxBonds n) (bondExponents n)
    (fun _ => β) σ * FiniteSpin.monomial p σ
  let G (σ : BoxConfig n) := FiniteSpin.boltzmann (boxBonds n) (bondExponents n) (fun _ => β) σ
  change ((∑ σ : Option ↥(box R) → Bool, F (σ ∘ embed)) /
    ∑ σ : Option ↥(box R) → Bool, G (σ ∘ embed)) = (∑ τ, F τ) / ∑ τ, G τ
  obtain ⟨c, hc, hsum⟩ := sum_pullbackSpinConfig embed
  rw [hsum F, hsum G, mul_div_mul_left _ _ hc.ne']

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
