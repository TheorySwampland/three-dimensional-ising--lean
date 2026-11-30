module

public import NonzeroQFT.TorusBoundaryComparisonData
public import NonzeroQFT.TorusBoxConditionalEdges
import Mathlib.Logic.Equiv.Prod

/-! Splitting a periodic spin configuration into the embedded box and its exterior. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- An assignment of spins to the complement of the embedded box. -/
abbrev TorusBoxExterior (r k : ℕ) : Type :=
  {z : Fin 3 → ZMod (2 ^ (k + 2)) // z ∉ torusBoxImage r k} → Bool

/-- Restrict the configuration to the torus exterior and pull back the interior
along the embedding of the box. -/
def torusBoxSplit (r k : ℕ) (hside : 2 * (r + 1) < 2 ^ (k + 2)) :
    ((Fin 3 → ZMod (2 ^ (k + 2))) → Bool) ≃ TorusBoxExterior r k × BoxConfig r :=
  (Equiv.piEquivPiSubtypeProd (· ∈ torusBoxImage r k) (fun _ => Bool)).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (torusBoxSiteEquiv r k (by omega)).symm (Equiv.refl Bool))))

@[simp] theorem torusBoxSplit_symm_interior (r k : ℕ)
    (hside : 2 * (r + 1) < 2 ^ (k + 2)) (o : TorusBoxExterior r k) (i : BoxConfig r)
    (x : ↥(box r)) : (torusBoxSplit r k hside).symm (o, i) (torusBoxMap k x.val) = i x := by
  let e := torusBoxSiteEquiv r k (by omega)
  have hx : torusBoxMap k x.val ∈ torusBoxImage r k := (e x).property
  change (if h : torusBoxMap k x.val ∈ torusBoxImage r k then i (e.symm ⟨_, h⟩)
    else o ⟨_, h⟩) = i x
  rw [dite_eq_left hx]
  exact congrArg i (e.symm_apply_apply x)

@[simp] theorem torusBoxSplit_symm_exterior (r k : ℕ)
    (hside : 2 * (r + 1) < 2 ^ (k + 2)) (o : TorusBoxExterior r k) (i : BoxConfig r)
    (z : {z : Fin 3 → ZMod (2 ^ (k + 2)) // z ∉ torusBoxImage r k}) :
    (torusBoxSplit r k hside).symm (o, i) z.val = o z := by
  change (if h : z.val ∈ torusBoxImage r k then
    i ((torusBoxSiteEquiv r k (by omega)).symm ⟨_, h⟩) else o ⟨_, h⟩) = o z
  rw [dite_eq_right z.property]

/-- Read the exterior spins as real signs at sites whose torus images are outside
the embedded box. At the remaining sites give the boundary function value one. -/
def torusBoxBoundary (r k : ℕ) (o : TorusBoxExterior r k) (x : Site) : ℝ :=
  if h : torusBoxMap k x ∈ torusBoxImage r k then 1
  else if o ⟨torusBoxMap k x, h⟩ then 1 else -1

theorem torusBoxBoundary_of_notMem (r k : ℕ) (o : TorusBoxExterior r k) (x : Site)
    (hx : torusBoxMap k x ∉ torusBoxImage r k) :
    torusBoxBoundary r k o x = (if o ⟨torusBoxMap k x, hx⟩ then 1 else -1) := by
  rw [torusBoxBoundary, dite_eq_right hx]

theorem abs_torusBoxBoundary_le_one (r k : ℕ) (o : TorusBoxExterior r k) (x : Site) :
    |torusBoxBoundary r k o x| ≤ 1 := by
  unfold torusBoxBoundary
  split
  · simp
  · split <;> simp

/-- Throughout the enlarged box, the assembled torus spin agrees with the
interior spin or its prescribed exterior value, as appropriate. -/
theorem torusBoxSplit_spin (r k : ℕ) (hside : 2 * (r + 1) < 2 ^ (k + 2))
    (o : TorusBoxExterior r k) (i : BoxConfig r) (x : Site) (hx : x ∈ box (r + 1)) :
    spinValue ((torusBoxSplit r k hside).symm (o, i) ∘ torusBoxMap k) x =
      boxExteriorSpin r (torusBoxBoundary r k o) i x := by
  by_cases h : x ∈ box r
  · rw [boxExteriorSpin_of_mem h, spinValue, Function.comp_apply,
      torusBoxSplit_symm_interior r k hside o i ⟨x, h⟩]
  · have hOut : torusBoxMap k x ∉ torusBoxImage r k :=
      (torusBoxMap_mem_image_iff r k hside hx).not.mpr h
    rw [boxExteriorSpin_of_notMem h, torusBoxBoundary_of_notMem r k o x hOut, spinValue,
      Function.comp_apply, torusBoxSplit_symm_exterior r k hside o i ⟨torusBoxMap k x, hOut⟩]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
