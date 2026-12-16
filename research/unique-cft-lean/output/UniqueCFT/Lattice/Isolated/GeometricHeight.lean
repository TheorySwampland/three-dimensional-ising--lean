module

public import UniqueCFT.Lattice.Record.Layers
import Mathlib.Tactic.Positivity

/-!
# A fixed number of nested levels at a geometric progression of radii

Composing lattice distance with the first index of a containing ball
preserves the nearest-neighbor bound. The existing two-shell layout
can then be used at a fixed level width, while all three physical
separations are as large as the prescribed ratio.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid Record

structure GeometricHeight where
  center : PlaneSite
  base : ℕ
  ratio : ℕ
  pos : 0 < base
  large : 2 ≤ ratio

namespace GeometricHeight

variable (G : GeometricHeight)

def radius (j : ℕ) : ℕ := G.ratio ^ j * G.base

theorem radius_pos (j : ℕ) : 0 < G.radius j :=
  Nat.mul_pos (pow_pos ((by decide : 0 < 2).trans_le G.large) _) G.pos

theorem radius_succ (j : ℕ) : G.radius (j+1) = G.ratio * G.radius j := by
  rw [radius,radius,pow_succ',mul_assoc]

theorem strict : StrictMono G.radius := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [G.radius_succ]
  exact lt_mul_of_one_lt_left (G.radius_pos _) G.large

theorem eventually_contains (m : ℕ) : ∃ j, m ≤ G.radius j :=
  ⟨m,G.strict.id_le m⟩

def level (m : ℕ) := Nat.find (G.eventually_contains m)

theorem level_iff (m j : ℕ) : G.level m ≤ j ↔ m ≤ G.radius j :=
  ⟨fun h => (Nat.find_spec (G.eventually_contains m)).trans (G.strict.monotone h),
    Nat.find_min' (G.eventually_contains m)⟩

theorem level_lip {m n k : ℕ} (h : m ≤ n + k) : G.level m ≤ G.level n + k := by
  rw [G.level_iff,add_comm (G.level n)]
  refine h.trans ?_
  rw [add_comm]
  exact (Nat.add_le_add_left ((G.level_iff n _).mp le_rfl) _).trans
    (G.strict.add_le_nat k (G.level n))

def height : Height :=
  let e := Height.distance {G.center} 0
  { value := fun x => G.level (e x)
    lipschitz := fun x y => G.level_lip (e.lipschitz x y)
    reflected := fun x => congrArg G.level (e.reflected x) }

theorem height_iff (x : Site) (j : ℕ) :
    G.height x ≤ j ↔ latticeRadius (x - planeEmbed G.center) ≤ G.radius j := by
  simpa [height,Height.distance] using G.level_iff (latticeRadius (x - planeEmbed G.center)) j

theorem high {x : Site} {j : ℕ} (h : j < G.height x) :
    G.radius j < latticeRadius (x - planeEmbed G.center) :=
  lt_of_not_ge fun he => h.not_ge ((G.height_iff _ _).mpr he)

def layers (n : ℕ) : Layers n ∅ :=
  ⟨Finset.empty_subset _,G.height,2,by decide⟩

variable {n : ℕ}

theorem shells {i : ↥(box n)} (hi : i ∈ (G.layers n).shells) :
    4 ≤ G.height i.val ∧ G.height i.val ≤ 12 := by
  have h : G.height i.val = 4 ∨ G.height i.val = 12 := (G.layers n).shells_height hi
  omega

theorem left {i : ↥(box n)} (hi : i ∈ (G.layers n).left.support (G.layers n).layout) :
    G.height i.val ≤ 6 := (G.layers n).left_height hi

theorem right {i : ↥(box n)} (hi : i ∈ (G.layers n).right.support (G.layers n).layout.swap) :
    10 ≤ G.height i.val := (G.layers n).right_height hi

theorem near {i : ↥(box n)} (hi : i ∈ planeBlock (G.layers n).layout.left_sub) :
    G.height i.val ≤ 2 := by
  obtain ⟨u,hu⟩ := (mem_planeBlock_iff _ _).mp hi
  rw [← hu]
  exact (Finset.mem_filter.mp u.prop).2

theorem far {i : ↥(box n)} (hi : i ∈ planeBlock (G.layers n).layout.right_sub) :
    14 ≤ G.height i.val := by
  obtain ⟨u,hu⟩ := (mem_planeBlock_iff _ _).mp hi
  rw [← hu]
  exact (Finset.mem_filter.mp u.prop).2

end GeometricHeight
end UniqueCFT.Isolated
end
