module

public import UniqueCFT.Lattice.Contact.Patch
public import IsingI.Wired.Local
public import IsingI.Harnack.Cut

/-! A complete ordinary cubic window inside a general finite network.
The site map is used only on the indicated cube. Extra vertices and
couplings are allowed on the outside, including at the outermost layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI Harnack

/-- All oriented bonds of the window are present, and a strict interior
site has no couplings leading away from its lattice neighborhood. -/
structure Intact {V : Type*} (J : V → V → ℝ) (a : Site → V) (o : Site) (R : ℕ) : Prop where
  inj : ∀ x y, latticeRadius (x - o) ≤ R → latticeRadius (y - o) ≤ R → a x = a y → x = y
  edge : ∀ x y, latticeRadius (x - o) ≤ R → latticeRadius (y - o) ≤ R →
    J (a x) (a y) = ∑ i : Fin 3, if y = x + Pi.single i 1 then criticalBeta else 0
  local_edge : ∀ x, latticeRadius (x - o) < R → ∀ v,
    (∀ y, latticeRadius (y - x) ≤ 1 → a y ≠ v) → J (a x) v = 0 ∧ J v (a x) = 0

/-- A point in the ambient network not represented in the window. -/
def Outside {V : Type*} (a : Site → V) (o : Site) (R : ℕ) (x : V) : Prop :=
  ∀ y, latticeRadius (y - o) ≤ R → a y ≠ x

/-- An arbitrary source supported on sites in the given window. -/
def Supported {V : Type*} (a : Site → V) (o : Site) (R : ℕ) (h : V → ℝ) : Prop :=
  ∀ x, Outside a o R x → h x = 0

/-- Boundary in coordinates relative to the center. -/
def shell (t : ℕ) : Finset ↥(box t) :=
  Finset.univ.filter fun x => t = latticeRadius x.val

theorem mem_shell {t : ℕ} (i : ↥(box t)) : i ∈ shell t ↔ t = latticeRadius i.val := by
  simp [shell]

variable {V : Type*} {J : V → V → ℝ} {a : Site → V} {o z : Site} {R t : ℕ}
    {x : V} {h : V → ℝ}

theorem Intact.subcube (H : Intact J a o R) (hz : latticeRadius (z - o) + t ≤ R) :
    Intact J a z t := by
  have hi (y : Site) (hy : latticeRadius (y - z) ≤ t) : latticeRadius (y - o) ≤ R := by
    have ht := radius_triangle y z o
    omega
  refine ⟨fun i j h₁ h₂ => H.inj i j (hi i h₁) (hi j h₂),
    fun i j h₁ h₂ => H.edge i j (hi i h₁) (hi j h₂), fun i h₁ => H.local_edge i ?_⟩
  have ht := radius_triangle i z o
  omega

theorem Intact.shrink (H : Intact J a o R) (ht : t ≤ R) : Intact J a o t :=
  H.subcube (by rwa [sub_self, latticeRadius_eq_zero.mpr rfl, zero_add])

theorem Outside.subcube (hx : Outside a o R x) (hz : latticeRadius (z - o) + t ≤ R) :
    Outside a z t x := by
  intro i hi
  apply hx
  have ht := radius_triangle i z o
  omega

theorem Outside.shrink (hx : Outside a o R x) (ht : t ≤ R) : Outside a o t x :=
  fun y hy => hx y (hy.trans ht)

theorem Supported.mono (hh : Supported a o t h) (ht : t ≤ R) : Supported a o R h :=
  fun x hx => hh x (hx.shrink ht)

theorem offset_radius (o u : Site) : latticeRadius (o + u - o) = latticeRadius u := by
  rw [add_sub_cancel_left]

theorem offset_mem (o : Site) (i : ↥(box t)) : latticeRadius (o + i.val - o) ≤ t := by
  rw [offset_radius]
  exact mem_box_iff_latticeRadius_le.mp i.property

/-- The patch using relative coordinates. -/
def Intact.patch (H : Intact J a o t) : Patch J (Wall.J (box t)) (shell t) where
  vertex := {
    toFun i := a (o + i.val)
    inj' i j he := Subtype.ext (add_left_cancel (H.inj _ _ (offset_mem o i) (offset_mem o j) he)) }
  internal i j := by
    change J (a (o + i.val)) (a (o + j.val)) = _
    rw [H.edge _ _ (offset_mem o i) (offset_mem o j), Wall.J]
    simp only [add_assoc, add_right_inj]
  cut i hi x hx := by
    have hlt : latticeRadius (o + i.val - o) < t := by
      exact lt_of_le_of_ne (offset_mem o i) (by
        rw [offset_radius, ne_eq, eq_comm]
        exact mt (mem_shell i).mpr hi)
    apply H.local_edge _ hlt
    intro y hy he
    apply hx
    have hy' : latticeRadius (y - o) ≤ t := by
      have htri := radius_triangle y (o + i.val) o
      omega
    refine ⟨⟨y - o, mem_box_iff_latticeRadius_le.mpr hy'⟩, ?_⟩
    change a (o + (y - o)) = x
    rwa [add_sub_cancel]

theorem Outside.not_mem_patch (hx : Outside a o t x) (H : Intact J a o t) :
    x ∉ Set.range H.patch.vertex := by
  rintro ⟨i, hi⟩
  exact hx _ (offset_mem o i) hi

/-- Embedding of an absolute-coordinate cube, used in comparison with
ordinary grid estimates in the same coordinates. -/
def Intact.embedding (H : Intact J a o R) : ↥(translate o (box R)) ↪ V where
  toFun i := a i.val
  inj' i j he := Subtype.ext (H.inj i.val j.val (mem_cube.mp i.property) (mem_cube.mp j.property) he)

theorem Intact.embedding_edge (H : Intact J a o R) (i j : ↥(translate o (box R))) :
    J (H.embedding i) (H.embedding j) = coupling (graph (translate o (box R))) i j := by
  rw [grid_coupling_eq_wall]
  exact H.edge _ _ (mem_cube.mp i.property) (mem_cube.mp j.property)

theorem Intact.not_mem_embedding (H : Intact J a o R) {v : V} (hv : v ∉ Set.range H.embedding) :
    Outside a o R v :=
  fun i hi he => hv ⟨⟨i, mem_cube.mpr hi⟩, he⟩

theorem Intact.disconnected (H : Intact J a o R) (i : Site) (hi : latticeRadius (i - o) < R)
    (v : V) (hv : Outside a o R v) : J (a i) v = 0 ∧ J v (a i) = 0 := by
  apply H.local_edge _ hi
  intro j hj
  apply hv
  have hd := radius_triangle j i o
  omega

end UniqueCFT.Contact
end
