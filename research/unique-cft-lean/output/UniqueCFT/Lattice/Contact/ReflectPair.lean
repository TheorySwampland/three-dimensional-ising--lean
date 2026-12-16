module

public import UniqueCFT.Lattice.Contact.Reflect

/-! Antisymmetry of the common local two-point reference difference
under interchange of its endpoints. The step can have any integer size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open UniqueCFT.Mixing IsingI.Harnack

/-- A spin read in absolute lattice coordinates, extended by zero. -/
def spinAt (D : Finset Site) (i : Site) (σ : ↥D → Bool) : ℝ :=
  if hi : i ∈ D then sgn (σ ⟨i, hi⟩) else 0

/-- The centered two-point difference, before division by the step. -/
def pairStep (D : Finset Site) (x y e : Site) (σ : ↥D → Bool) : ℝ :=
  (spinAt D (x + e) σ - spinAt D (x - e) σ) * spinAt D y σ

variable {D : Finset Site} {o x y e : Site} {t : ℕ}
    (hT : Grid.translate o (box t) ⊆ D)

theorem spinAt_mem {i : Site} (hi : i ∈ D) (σ : ↥D → Bool) :
    spinAt D i σ = sgn (σ ⟨i, hi⟩) :=
  dite_eq_left hi

theorem spinAt_reflect {i : Site} (hi : latticeRadius (i - o) ≤ t) (σ : ↥D → Bool) :
    spinAt D i (σ ∘ reflect hT) = spinAt D (2 • o - i) σ := by
  have hi' := hT (mem_cube.mpr hi)
  have hj' := hT (mem_cube.mpr ((center_radius o i).trans_le hi))
  rw [spinAt_mem hi', spinAt_mem hj', Function.comp_apply]
  exact congrArg (fun v : ↥D => sgn (σ v)) (Subtype.ext (reflect_val hT _ hi))

private theorem midpoint_in_cube (hpos : latticeRadius (x + e - o) ≤ t)
    (hneg : latticeRadius (x - e - o) ≤ t) : latticeRadius (x - o) ≤ t := by
  refine Finset.sup_le fun i _ => ?_
  have hu := (coord_bound _ i).trans hpos
  have hv := (coord_bound _ i).trans hneg
  simp only [Pi.sub_apply, Pi.add_apply] at hu hv ⊢
  omega

theorem pairStep_local (D : Finset Site)
    (hpos : latticeRadius (x + e - o) ≤ t) (hneg : latticeRadius (x - e - o) ≤ t)
    (hy : latticeRadius (y - o) ≤ t) : SpinLocal (inside D o t) (pairStep D x y e) := by
  intro σ τ h
  have hs (i) (hi : latticeRadius (i - o) ≤ t) : spinAt D i σ = spinAt D i τ := by
    by_cases hm : i ∈ D
    · rw [spinAt_mem hm, spinAt_mem hm, h _ (mem_inside.mpr hi)]
    · simp [spinAt, hm]
  rw [pairStep, pairStep, hs _ hpos, hs _ hneg, hs _ hy]

theorem pairStep_reflect (hxy : x + y = 2 • o)
    (hpos : latticeRadius (x + e - o) ≤ t) (hneg : latticeRadius (x - e - o) ≤ t)
    (σ : ↥D → Bool) :
    pairStep D x y e (σ ∘ reflect hT) = -pairStep D y x e σ := by
  have hy : latticeRadius (y - o) ≤ t := by
    have he : 2 • o - x = y := by rw [← hxy]; abel
    rw [← he, center_radius]
    exact midpoint_in_cube hpos hneg
  rw [pairStep, pairStep, spinAt_reflect hT hpos, spinAt_reflect hT hneg,
    spinAt_reflect hT hy, ← hxy, show x + y - (x + e) = y - e by abel,
    show x + y - (x - e) = y + e by abel, add_sub_cancel_right]
  ring

theorem project_neg {V : Type*} [Fintype V] (J : V → V → ℝ) (T : Finset V)
    (F : (V → Bool) → ℝ) (σ : V → Bool) :
    project J T (fun τ => -F τ) σ = -project J T F σ := by
  simp only [project, observed, mul_neg, ← neg_div, ← Finset.sum_neg_distrib, neg_ite, neg_zero]

/-- On a common constant boundary pattern, the two projected terms
cancel. More generally the boundary patterns need only be reflected. -/
theorem project_pairStep_reflect (hxy : x + y = 2 • o)
    (hpos : latticeRadius (x + e - o) ≤ t) (hneg : latticeRadius (x - e - o) ≤ t)
    (σ : ↥D → Bool) :
    project (coupling (Grid.graph D)) (surface D o t) (pairStep D x y e) σ =
      -project (coupling (Grid.graph D)) (surface D o t) (pairStep D y x e) (σ ∘ reflect hT) := by
  have hy : latticeRadius (y - o) ≤ t := by
    have he : 2 • o - x = y := by rw [← hxy]; abel
    rw [← he, center_radius]
    exact midpoint_in_cube hpos hneg
  have hm := project_reflect hT (pairStep_local D hpos hneg hy) (σ ∘ reflect hT)
  have he : (σ ∘ reflect hT) ∘ reflect hT = σ := by
    funext v
    exact congrArg σ (reflectAt_involutive hT v)
  rw [he, funext (pairStep_reflect hT hxy hpos hneg), project_neg] at hm
  exact hm.symm

end UniqueCFT.Contact
end
