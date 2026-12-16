module

public import UniqueCFT.Lattice.Mirror.Cover.Surface
import UniqueCFT.Lattice.Mirror.Cover.Tile
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Separated patch centers on a lattice surface

Choose a maximal separated subset. The number of centers is controlled
by a two-dimensional tile count, even when the ambient finite domain
intersects the surface in an arbitrary set.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open Mirror.Cover

variable {D : Finset Site} {o : Site} {s t : ℕ} {P : Finset ↥D}

/-- Distinct centers are more than one patch radius apart. -/
def Spaced (P : Finset ↥D) (s : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → s < latticeRadius (x.val - y.val)

/-- A covering by patches of radius `s`, with centers on the surface. -/
structure SurfaceNet (D : Finset Site) (o : Site) (t s : ℕ) (P : Finset ↥D) : Prop where
  subset : P ⊆ surface D o t
  spaced : Spaced P s
  cover : ∀ x ∈ surface D o t, ∃ p ∈ P, latticeRadius (x.val - p.val) ≤ s

/-- The part of the surface in the patch around `p`. -/
def surfacePatch (D : Finset Site) (o : Site) (t s : ℕ) (p : ↥D) : Finset ↥D :=
  (surface D o t).filter fun x => latticeRadius (x.val - p.val) ≤ s

theorem exists_surfaceNet (D : Finset Site) (o : Site) (t s : ℕ) :
    ∃ P, SurfaceNet D o t s P := by
  let A := (surface D o t).powerset.filter fun P => Spaced P s
  have hne : A.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Spaced]⟩⟩
  obtain ⟨P, hP, hmax⟩ := A.exists_max_image Finset.card hne
  obtain ⟨hsub, hsp⟩ := Finset.mem_filter.mp hP
  have hs := Finset.mem_powerset.mp hsub
  refine ⟨P, hs, hsp, ?_⟩
  intro x hx
  by_contra! hfar
  have hn : x ∉ P := by
    intro hi
    have hz : latticeRadius (x.val - x.val) ≤ 0 :=
      mem_box_iff_latticeRadius_le.mp (by simp [box]; rfl)
    exact (hfar x hi).not_ge (hz.trans (Nat.zero_le _))
  have hnew : Spaced (insert x P) s := by
    intro y hy z hz hne'
    rcases Finset.mem_insert.mp hy with rfl | hyP <;>
      rcases Finset.mem_insert.mp hz with rfl | hzP
    · exact (hne' rfl).elim
    · exact hfar z hzP
    · rw [radius_symm]
      exact hfar y hyP
    · exact hsp y hyP z hzP hne'
  have hb := hmax (insert x P) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hs), hnew⟩)
  rw [Finset.card_insert_of_notMem hn] at hb
  omega

private theorem exists_surface_tile {x : Site} (hx : latticeRadius x = t) (s : ℕ) :
    ∃ p : Tile t t s, p.Contains x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty) (fun j => (x j).natAbs)
  have hj' : (x j).natAbs = t := hj.symm.trans hx
  have axes : ∀ j : Fin 3, ∃ a b, ∀ i, i = j ∨ i = a ∨ i = b := by decide
  obtain ⟨a, b, hab⟩ := axes j
  have ha : (x a).natAbs ≤ 2 * t := by
    have := (coord_bound x a).trans hx.le
    omega
  obtain ⟨u, hu⟩ := exists_cell ha s
  obtain ⟨v, hv⟩ := exists_cell ((coord_bound x b).trans hx.le) s
  by_cases he : 0 ≤ x j
  · exact ⟨(j, a, b, true, u, v), hab, by simp; omega, hu, hv⟩
  · exact ⟨(j, a, b, false, u, v), hab, by simp; omega, hu, hv⟩

/-- A surface covered at resolution `s` uses at most quadratically
many patches in the radius ratio. -/
theorem SurfaceNet.card_le (h : SurfaceNet D o t s P) {K : ℕ} (ht : t ≤ K * s) :
    P.card ≤ 54 * (4 * K + 1) * (2 * K + 1) := by
  have htile : ∀ x : ↥P, ∃ p : Tile t t s, p.Contains (x.val.val - o) :=
    fun x => exists_surface_tile (mem_surface.mp (h.subset x.property)) s
  choose f hf using htile
  have hinj : Function.Injective f := by
    intro x y he
    have hx := hf x
    rw [he] at hx
    have hd := Tile.diameter hx (hf y)
    rw [sub_sub_sub_cancel_right] at hd
    exact Subtype.ext (by_contra fun hn =>
      (h.spaced _ x.property _ y.property hn).not_ge hd)
  rw [← Fintype.card_coe P]
  refine (Fintype.card_le_of_injective f hinj).trans ?_
  simp only [Tile, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h₁ : 2 * (2 * t) / (s + 1) ≤ 4 * K := by
    apply Nat.div_le_of_le_mul
    rw [add_mul, mul_comm s, mul_assoc, one_mul]
    omega
  have h₂ : 2 * t / (s + 1) ≤ 2 * K := by
    apply Nat.div_le_of_le_mul
    rw [add_mul, mul_comm s, mul_assoc, one_mul]
    omega
  calc
    _ ≤ 3 * (3 * (3 * (2 * ((4 * K + 1) * (2 * K + 1))))) := by gcongr
    _ = _ := by ring

end UniqueCFT.Mixing
end
