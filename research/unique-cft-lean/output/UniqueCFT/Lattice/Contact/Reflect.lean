module

public import UniqueCFT.Lattice.Contact.ReflectProject
public import UniqueCFT.Lattice.Mirror.Cover.Surface
public import IsingI.Wired.Local

/-! Central reflection of a complete finite cube. The exterior domain
can be asymmetric. Once the boundary spins are prescribed, all exterior
weights cancel from the local projected test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing IsingI Harnack

variable {D : Finset Site} {o : Site} {t : ℕ}
    (hT : Grid.translate o (box t) ⊆ D)

theorem center_radius (o x : Site) :
    latticeRadius (2 • o - x - o) = latticeRadius (x - o) := by
  rw [show 2 • o - x - o = o - x by abel, radius_symm]

def reflectAt (v : ↥D) : ↥D :=
  if hv : latticeRadius (v.val - o) ≤ t then
    ⟨2 • o - v.val, hT (mem_cube.mpr ((center_radius o v.val).trans_le hv))⟩ else v

theorem reflectAt_involutive : Function.Involutive (reflectAt hT) := by
  intro v
  by_cases h : latticeRadius (v.val - o) ≤ t
  · apply Subtype.ext
    simp only [reflectAt, dite_eq_left h, center_radius, sub_sub_cancel]
  · simp [reflectAt, h]

/-- Reflect in the center of the window and leave all other sites fixed. -/
def reflect : Equiv.Perm ↥D := (reflectAt_involutive hT).toPerm

theorem reflect_val (v : ↥D) (hv : latticeRadius (v.val - o) ≤ t) :
    (reflect hT v).val = 2 • o - v.val := by
  change (reflectAt hT v).val = _
  rw [reflectAt, dite_eq_left hv]

theorem reflect_outside (v : ↥D) (hv : t < latticeRadius (v.val - o)) :
    reflect hT v = v := dite_eq_right (not_le.mpr hv)

theorem reflect_radius (v : ↥D) :
    latticeRadius ((reflect hT v).val - o) = latticeRadius (v.val - o) := by
  rcases le_or_gt (latticeRadius (v.val - o)) t with hv | hv
  · rw [reflect_val hT v hv, center_radius]
  · rw [reflect_outside hT v hv]

theorem coupling_reflect (v : ↥D) (hv : v ∈ inside D o t)
    (w : ↥D) (hw : w ∈ inside D o t) :
    coupling (Grid.graph D) (reflect hT v) (reflect hT w) = coupling (Grid.graph D) w v := by
  rw [grid_coupling_eq_wall, Wall.J, Wall.J,
    reflect_val hT v (mem_inside.mp hv), reflect_val hT w (mem_inside.mp hw)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : 2 • o - w.val = 2 • o - v.val + Pi.single i 1 ↔
      v.val = w.val + Pi.single i 1 := by
    rw [← sub_eq_iff_eq_add, ← sub_add_eq_sub_sub, sub_right_inj, eq_comm]
  simp only [he]

/-- Reflection commutes with prediction from the boundary even if
the exterior has no symmetries. -/
theorem project_reflect {F : (↥D → Bool) → ℝ} (hF : SpinLocal (inside D o t) F)
    (σ : ↥D → Bool) :
    project (coupling (Grid.graph D)) (surface D o t) (fun τ => F (τ ∘ reflect hT)) σ =
      project (coupling (Grid.graph D)) (surface D o t) F (σ ∘ reflect hT) :=
  project_of_reversing (reflect hT) (fun v => by simp only [mem_inside, reflect_radius])
    (fun v => by simp only [mem_surface, reflect_radius]) (surface_subset_inside D o t)
    (cut_inside D o t) (coupling_reflect hT) hF σ

end UniqueCFT.Contact
end
