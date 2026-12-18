module

public import StressTensor.Route.Geometry.Site

/-! Nearest neighbors cannot lie on strictly opposite sides of a lattice
mirror. Thus a single group element moves both endpoints into the closed
chamber, even on its boundary. Keep the original bond label throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route.Geometry

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxBond boxBonds boxBondTarget mem_boxBonds)

variable {f : Fold} {g : Site → Site} {R : ℕ}

def Mirror (f : Fold) (g : Site → Site) : Prop :=
  g = id ∨ g = f.s ∨ g = f.t ∨ g = f.s ∘ f.t

def Covers (f : Fold) : Prop :=
  ∀ e : BoxBond, ∃ g : Site → Site, Mirror f g ∧ f.accept (g e.1) ∧ f.accept (g (boxBondTarget e))

private theorem covers_of_cases (f : Fold)
    (hp : ∀ (x : Site) (d : Fin 3), let y := x + Pi.single d 1
      (f.accept x ∧ f.accept y) ∨ (f.accept (f.s x) ∧ f.accept (f.s y)) ∨
      (f.accept (f.t x) ∧ f.accept (f.t y)) ∨
      (f.accept (f.s (f.t x)) ∧ f.accept (f.s (f.t y)))) : Covers f := by
  rintro ⟨x,d⟩
  rcases hp x d with h | h | h | h
  · exact ⟨id, Or.inl rfl, h⟩
  · exact ⟨f.s, Or.inr (Or.inl rfl), h⟩
  · exact ⟨f.t, Or.inr (Or.inr (Or.inl rfl)), h⟩
  · exact ⟨f.s ∘ f.t, Or.inr (Or.inr (Or.inr rfl)), h⟩

theorem diagonal_covers : Covers diagonal := by
  apply covers_of_cases
  intro x d
  fin_cases d <;> simp [diagonal, diagonalS, diagonalT, diagonalChamber] <;> omega

theorem coordinate_covers : Covers coordinate := by
  apply covers_of_cases
  intro x d
  fin_cases d <;> simp [coordinate, coordinateS, coordinateT, coordinateChamber] <;> omega

theorem Mirror.inv (hg : Mirror f g) : Function.Involutive g := by
  rcases hg with rfl | rfl | rfl | rfl
  · exact fun _ => rfl
  · exact f.inv_s
  · exact f.inv_t
  intro x
  simp only [Function.comp_apply, ← f.comm (f.t x), f.inv_t x, f.inv_s x]

theorem Mirror.box (hg : Mirror f g) {x : Site} (hx : x ∈ box R) : g x ∈ box R := by
  rcases hg with rfl | rfl | rfl | rfl
  · exact hx
  · exact f.box_s hx
  · exact f.box_t hx
  exact f.box_s (f.box_t hx)

theorem Mirror.mem (hg : Mirror f g) (x : Site) : g x ∈ orbit f.s f.t x := by
  rcases hg with rfl | rfl | rfl | rfl <;> simp [orbit]

theorem Mirror.preimage (hg : Mirror f g) (x : Site) : x ∈ orbit f.s f.t (g x) := by
  have he := hg.mem (g x)
  rwa [hg.inv x] at he

theorem Mirror.fixed (hg : Mirror f g) {x : Site} (ha : f.accept x) (hb : f.accept (g x)) :
    g x = x := by
  by_contra hne
  exact Finset.disjoint_left.mp (f.separate hb ha hne) (hg.preimage x) (by simp [orbit])

def selector (hf : Covers f) (e : BoxBond) : Site → Site := (hf e).choose

theorem selected (hf : Covers f) (e : BoxBond) :
    Mirror f (selector hf e) ∧ f.accept (selector hf e e.1) ∧
      f.accept (selector hf e (boxBondTarget e)) :=
  (hf e).choose_spec

def left (hf : Covers f) (e : BoxBond) : Site := selector hf e e.1
def right (hf : Covers f) (e : BoxBond) : Site := selector hf e (boxBondTarget e)

theorem valid_left (hf : Covers f) (e : BoxBond) (he : e ∈ boxBonds R) : Valid f R (left hf e) :=
  ⟨(selected hf e).2.1, (selected hf e).1.box (mem_boxBonds.mp he).1⟩

theorem valid_right (hf : Covers f) (e : BoxBond) (he : e ∈ boxBonds R) : Valid f R (right hf e) :=
  ⟨(selected hf e).2.2, (selected hf e).1.box (mem_boxBonds.mp he).2⟩

theorem no_loop (hf : Covers f) (e : BoxBond) : left hf e ≠ right hf e := by
  apply (selected hf e).1.inv.injective.ne
  intro he
  have := congrFun he e.2
  simp [boxBondTarget] at this

theorem retained (hf : Covers f) {x : Site} (d : Fin 3)
    (hx : Valid f R x) (hy : Valid f R (x + Pi.single d 1)) :
    (x,d) ∈ boxBonds R ∧ left hf (x,d) = x ∧ right hf (x,d) = x + Pi.single d 1 := by
  obtain ⟨hg, hu, hv⟩ := selected hf (x,d)
  exact ⟨mem_boxBonds.mpr ⟨hx.2, hy.2⟩, hg.fixed hx.1 hu, hg.fixed hy.1 hv⟩

theorem orbit_card_le (s t : Site → Site) (x : Site) : (orbit s t x).card ≤ 4 := by
  have h₁ := Finset.card_insert_le x ({s x, t x, s (t x)} : Finset Site)
  have h₂ := Finset.card_insert_le (s x) ({t x, s (t x)} : Finset Site)
  have h₃ := Finset.card_insert_le (t x) ({s (t x)} : Finset Site)
  rw [Finset.card_singleton] at h₃
  unfold orbit
  omega

/-- At most six original bonds touch each of at most four preimages.
The estimate counts multiplicities, not just distinct neighbors. -/
theorem degree (hf : Covers f) (R : ℕ) (x : Site) :
    ((boxBonds R).filter (fun e => left hf e = x ∨ right hf e = x)).card ≤ 24 := by
  let U := orbit f.s f.t x ×ˢ (Finset.univ : Finset (Fin 3))
  let lower (e : BoxBond) : BoxBond := (e.1 - Pi.single e.2 1, e.2)
  have hU : U.card ≤ 12 := by
    unfold U
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right 3 (orbit_card_le f.s f.t x)
  refine le_trans (Finset.card_le_card (t := U ∪ U.image lower) ?_)
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add hU
      (Finset.card_image_le.trans hU)) : _ ≤ 24))
  intro e he
  have hg := (selected hf e).1
  rcases (Finset.mem_filter.mp he).2 with hu | hv
  · apply Finset.mem_union_left
    exact Finset.mem_product.mpr ⟨hu ▸ hg.preimage e.1, Finset.mem_univ _⟩
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(boxBondTarget e,e.2), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩)
    · exact hv ▸ hg.preimage (boxBondTarget e)
    simp [lower, boxBondTarget]

end StressTensor.Route.Geometry
end
