module

public import IsingI.Harnack.Cut

/-! The lattice surface as a separator in any finite ambient vertex set.
Both closed regions include the separating surface. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

def inside (D : Finset Site) (o : Site) (r : ℕ) : Finset ↥D :=
  Finset.univ.filter fun x => latticeRadius (x.val - o) ≤ r

def outside (D : Finset Site) (o : Site) (r : ℕ) : Finset ↥D :=
  Finset.univ.filter fun x => r ≤ latticeRadius (x.val - o)

def surface (D : Finset Site) (o : Site) (r : ℕ) : Finset ↥D :=
  Finset.univ.filter fun x => latticeRadius (x.val - o) = r

variable {D : Finset Site} {o : Site} {r R : ℕ} {x : ↥D}

@[simp] theorem mem_inside : x ∈ inside D o r ↔ latticeRadius (x.val - o) ≤ r := by
  simp [inside]

@[simp] theorem mem_outside : x ∈ outside D o r ↔ r ≤ latticeRadius (x.val - o) := by
  simp [outside]

@[simp] theorem mem_surface : x ∈ surface D o r ↔ latticeRadius (x.val - o) = r := by
  simp [surface]

variable (D o r)

theorem surface_subset_inside : surface D o r ⊆ inside D o r :=
  fun _ hx => mem_inside.mpr (mem_surface.mp hx).le

theorem surface_subset_outside : surface D o r ⊆ outside D o r :=
  fun _ hx => mem_outside.mpr (mem_surface.mp hx).ge

theorem inside_mono (hr : r ≤ R) : inside D o r ⊆ inside D o R :=
  fun _ hx => mem_inside.mpr ((mem_inside.mp hx).trans hr)

theorem outside_anti (hr : r ≤ R) : outside D o R ⊆ outside D o r :=
  fun _ hx => mem_outside.mpr (hr.trans (mem_outside.mp hx))

theorem cut_inside : ∀ x ∈ inside D o r, x ∉ surface D o r →
    ∀ y, y ∉ inside D o r →
      coupling (graph D) x y = 0 ∧ coupling (graph D) y x = 0 := by
  intro x hx hx' y hy
  exact cut o r x y (lt_of_le_of_ne (mem_inside.mp hx) (mt mem_surface.mpr hx'))
    (lt_of_not_ge (mt mem_inside.mpr hy))

theorem cut_outside : ∀ x ∈ outside D o r, x ∉ surface D o r →
    ∀ y, y ∉ outside D o r →
      coupling (graph D) x y = 0 ∧ coupling (graph D) y x = 0 := by
  intro x hx hx' y hy
  exact (cut o r y x (lt_of_not_ge (mt mem_outside.mpr hy))
    (lt_of_le_of_ne (mem_outside.mp hx) (Ne.symm (mt mem_surface.mpr hx')))).symm

end UniqueCFT.Mixing
end
