module

public import NonzeroQFT.BalancedLowerSimon
public import NonzeroQFT.BalancedLowerSimonGhost

/-! The boundary bonds of a translated inner box in the finite ghost graph. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Bonds of the outer ghost graph with exactly one endpoint in the translated inner box. -/
def ghostCrossingBonds (n R : ℕ) (d : Site) : Finset BoxBond :=
  (plusGhostBonds R).filter fun b =>
    (b.1 - d ∈ box n ∧ boxBondTarget b - d ∉ box n) ∨
      (boxBondTarget b - d ∈ box n ∧ b.1 - d ∉ box n)

theorem mem_ghostCrossingBonds {n R : ℕ} {d : Site} {b : BoxBond} :
    b ∈ ghostCrossingBonds n R d ↔ b ∈ plusGhostBonds R ∧
      ((b.1 - d ∈ box n ∧ boxBondTarget b - d ∉ box n) ∨
        (boxBondTarget b - d ∈ box n ∧ b.1 - d ∉ box n)) :=
  Finset.mem_filter

theorem mem_ghostCrossingBonds_iff_vertices {n R : ℕ} {d : Site} {b : BoxBond}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) :
    b ∈ ghostCrossingBonds n R d ↔ b ∈ plusGhostBonds R ∧
      ((ghostLeft R b ∈ ghostInnerVertices n R d ∧ ghostRight R b ∉ ghostInnerVertices n R d) ∨
        (ghostRight R b ∈ ghostInnerVertices n R d ∧ ghostLeft R b ∉ ghostInnerVertices n R d)) := by
  simp only [mem_ghostCrossingBonds, ghostLeft, ghostRight, ghostVertex_mem_innerVertices hMap]

/-- The inside endpoint of a crossing bond, in coordinates centered at the inner box. -/
def ghostCrossingInside (n : ℕ) (d : Site) (b : BoxBond) : Site :=
  if b.1 - d ∈ box n then b.1 - d else boxBondTarget b - d

/-- The outside endpoint of a crossing bond, in coordinates centered at the inner box. -/
def ghostCrossingOutside (n : ℕ) (d : Site) (b : BoxBond) : Site :=
  if b.1 - d ∈ box n then boxBondTarget b - d else b.1 - d

theorem ghostCrossingInside_mem {n R : ℕ} {d : Site} {b : BoxBond}
    (hb : b ∈ ghostCrossingBonds n R d) : ghostCrossingInside n d b ∈ box n := by
  rcases (mem_ghostCrossingBonds.mp hb).2 with ⟨h, _⟩ | ⟨h, h'⟩
  · simp [ghostCrossingInside, h]
  · simpa [ghostCrossingInside, h'] using h

theorem ghostCrossingOutside_not_mem {n R : ℕ} {d : Site} {b : BoxBond}
    (hb : b ∈ ghostCrossingBonds n R d) : ghostCrossingOutside n d b ∉ box n := by
  rcases (mem_ghostCrossingBonds.mp hb).2 with ⟨h, h'⟩ | ⟨_, h⟩
  · simpa [ghostCrossingOutside, h] using h'
  · simp [ghostCrossingOutside, h]

theorem ghostCrossingInside_vertex {n R : ℕ} {d : Site} {b : BoxBond}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) :
    ghostVertex R (ghostCrossingInside n d b + d) =
      if ghostLeft R b ∈ ghostInnerVertices n R d then ghostLeft R b else ghostRight R b := by
  simp only [ghostLeft, ghostRight, ghostVertex_mem_innerVertices hMap]
  by_cases h : b.1 - d ∈ box n <;> simp [ghostCrossingInside, h]

theorem ghostCrossingOutside_vertex {n R : ℕ} {d : Site} {b : BoxBond}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) :
    ghostVertex R (ghostCrossingOutside n d b + d) =
      if ghostLeft R b ∈ ghostInnerVertices n R d then ghostRight R b else ghostLeft R b := by
  simp only [ghostLeft, ghostRight, ghostVertex_mem_innerVertices hMap]
  by_cases h : b.1 - d ∈ box n <;> simp [ghostCrossingOutside, h]

private def crossingSteps (n : ℕ) : Finset (Site × (Fin 3 × Bool)) :=
  ((box n) ×ˢ Finset.univ).filter fun p => p.1 + signedCoordinateStep p.2 ∉ box n

private theorem mem_crossingSteps {n : ℕ} {p : Site × (Fin 3 × Bool)} :
    p ∈ crossingSteps n ↔ p.1 ∈ box n ∧ p.1 + signedCoordinateStep p.2 ∉ box n := by
  simp [crossingSteps]

private theorem signedCoordinateStep_false (j : Fin 3) :
    signedCoordinateStep (j, false) = -Pi.single j (1 : ℤ) := by
  funext i
  by_cases h : i = j <;> simp [signedCoordinateStep, h, Pi.single_eq_of_ne]

private def crossingStepOfBond (n : ℕ) (d : Site) (b : BoxBond) : Site × (Fin 3 × Bool) :=
  (ghostCrossingInside n d b, b.2, decide (b.1 - d ∈ box n))

private def bondOfCrossingStep (d : Site) (p : Site × (Fin 3 × Bool)) : BoxBond :=
  if p.2.2 then (p.1 + d, p.2.1) else (p.1 + d - Pi.single p.2.1 1, p.2.1)

private theorem crossingStepOfBond_step (n : ℕ) (d : Site) (b : BoxBond) :
    ghostCrossingInside n d b + signedCoordinateStep (crossingStepOfBond n d b).2 =
      ghostCrossingOutside n d b := by
  by_cases h : b.1 - d ∈ box n
  · simp [crossingStepOfBond, ghostCrossingInside, ghostCrossingOutside, h,
      signedCoordinateStep, boxBondTarget]
    abel
  · simp [crossingStepOfBond, ghostCrossingInside, ghostCrossingOutside, h,
      signedCoordinateStep_false, boxBondTarget]
    abel

private theorem crossingStepOfBond_mem {n R : ℕ} {d : Site} {b : BoxBond}
    (hb : b ∈ ghostCrossingBonds n R d) : crossingStepOfBond n d b ∈ crossingSteps n := by
  rw [mem_crossingSteps]
  change ghostCrossingInside n d b ∈ box n ∧
    ghostCrossingInside n d b + signedCoordinateStep (crossingStepOfBond n d b).2 ∉ box n
  rw [crossingStepOfBond_step]
  exact ⟨ghostCrossingInside_mem hb, ghostCrossingOutside_not_mem hb⟩

private theorem translate_back_neg_step (x d : Site) (j : Fin 3) :
    x + d - Pi.single j 1 - d = x + signedCoordinateStep (j, false) := by
  rw [signedCoordinateStep_false]
  abel

private theorem translate_back_pos_step (x d : Site) (j : Fin 3) :
    x + d + Pi.single j 1 - d = x + signedCoordinateStep (j, true) := by
  change x + d + Pi.single j 1 - d = x + Pi.single j 1
  abel

private theorem bondOfCrossingStep_mem {n R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) {p : Site × (Fin 3 × Bool)}
    (hp : p ∈ crossingSteps n) : bondOfCrossingStep d p ∈ ghostCrossingBonds n R d := by
  rcases p with ⟨x, j, s⟩
  obtain ⟨hx, hy⟩ := mem_crossingSteps.mp hp
  have hX : x + d ∈ box R := hMap x hx
  cases s
  · simp only [mem_ghostCrossingBonds, mem_plusGhostBonds, bondOfCrossingStep,
      Bool.false_eq_true, ite_false, boxBondTarget, sub_add_cancel, add_sub_cancel_right,
      translate_back_neg_step]
    exact ⟨Or.inr hX, Or.inr ⟨hx, hy⟩⟩
  · simp only [mem_ghostCrossingBonds, mem_plusGhostBonds, bondOfCrossingStep,
      ite_true, boxBondTarget, add_sub_cancel_right, translate_back_pos_step]
    exact ⟨Or.inl hX, Or.inl ⟨hx, hy⟩⟩

private theorem bondOfCrossingStep_left_inv (n : ℕ) (d : Site) (b : BoxBond) :
    bondOfCrossingStep d (crossingStepOfBond n d b) = b := by
  rcases b with ⟨x, j⟩
  by_cases hx : x - d ∈ box n
  · simp [bondOfCrossingStep, crossingStepOfBond, ghostCrossingInside, hx]
  · simp [bondOfCrossingStep, crossingStepOfBond, ghostCrossingInside, hx, boxBondTarget]

private theorem bondOfCrossingStep_right_inv {n : ℕ} (d : Site)
    {p : Site × (Fin 3 × Bool)} (hp : p ∈ crossingSteps n) :
    crossingStepOfBond n d (bondOfCrossingStep d p) = p := by
  rcases p with ⟨x, j, s⟩
  obtain ⟨hx, hy⟩ := mem_crossingSteps.mp hp
  cases s
  · have h : x + d - Pi.single j 1 - d ∉ box n := by
      rw [translate_back_neg_step]
      exact hy
    simp [bondOfCrossingStep, crossingStepOfBond, ghostCrossingInside, boxBondTarget, h]
  · simp [bondOfCrossingStep, crossingStepOfBond, ghostCrossingInside, hx]

/-- The sum of sites in two centered boxes belongs to the box of the summed radius. -/
theorem add_mem_box_add {r s : ℕ} {x y : Site} (hx : x ∈ box r) (hy : y ∈ box s) :
    x + y ∈ box (r + s) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply] at hx hy ⊢
  intro i
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hyl, hyu⟩ := hy i
  constructor <;> omega

private theorem signedCoordinateStep_mem_box_one (p : Fin 3 × Bool) :
    signedCoordinateStep p ∈ box 1 := by
  rcases p with ⟨j, b⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_one]
  intro i
  by_cases h : i = j <;> cases b <;> norm_num [signedCoordinateStep, Pi.single_eq_of_ne, h]

/-- A nearest-neighbor step leaving the inner box lands in the next centered box. -/
theorem ghostCrossingOutside_mem_succ {n R : ℕ} {d : Site} {b : BoxBond}
    (hb : b ∈ ghostCrossingBonds n R d) : ghostCrossingOutside n d b ∈ box (n + 1) := by
  rw [← crossingStepOfBond_step n d b]
  exact add_mem_box_add (ghostCrossingInside_mem hb)
    (signedCoordinateStep_mem_box_one (crossingStepOfBond n d b).2)

/-- Enumerate the ghost-graph boundary by the signed nearest-neighbor edges leaving the
centered inner box. Distinct lattice bonds that meet the ghost stay separate. -/
theorem sum_ghostCrossingBonds_eq_sum_signedBoundaryEdges {n R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box n, x + d ∈ box R) {A : Type*} [AddCommMonoid A] (F : Site → A) :
    ∑ b ∈ ghostCrossingBonds n R d, F (ghostCrossingInside n d b) =
      ∑ e ∈ signedBoundaryEdges (box n), F e.1 := by
  calc
    _ = ∑ p ∈ crossingSteps n, F p.1 :=
      Finset.sum_bij' (fun b _ => crossingStepOfBond n d b) (fun p _ => bondOfCrossingStep d p)
        (fun _ h => crossingStepOfBond_mem h) (fun _ h => bondOfCrossingStep_mem hMap h)
        (fun b _ => bondOfCrossingStep_left_inv n d b) (fun _ h => bondOfCrossingStep_right_inv d h)
        (fun _ _ => rfl)
    _ = _ := by
      unfold signedBoundaryEdges crossingSteps
      rw [Finset.sum_image]
      rintro ⟨x, j⟩ _ ⟨y, k⟩ _ he
      have hxy : x = y := congrArg Prod.fst he
      subst y
      exact Prod.ext rfl (signedCoordinateStep_injective (add_left_cancel (congrArg Prod.snd he)))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
