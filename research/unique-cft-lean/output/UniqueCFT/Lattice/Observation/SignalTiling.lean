module

public import UniqueCFT.Observation.SignalColor
public import IsingI.Harnack.Cut
import Mathlib.Tactic.Ring

/-! A concrete three-dimensional coloring of lattice blocks. Quotients
and residues use Euclidean division, including negative coordinates.
Twenty-seven colors separate the width-s blocks by two shell radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal.GridColor

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Finset

/-- A block is specified by the three integer coordinate quotients. -/
def index (s : ℕ) (x : Site) : Site := fun j => x j / (s : ℤ)

def residue {s : ℕ} (hs : 0 < s) (x : ℤ) : Fin s :=
  ⟨(x % (s : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (show (0 : ℤ) < s by omega)
    omega⟩

theorem residue_eq {s : ℕ} (hs : 0 < s) {x y : ℤ}
    (h : residue hs x = residue hs y) : x % (s : ℤ) = y % (s : ℤ) := by
  have he := congrArg Fin.val h
  simp only [residue] at he
  have hx := Int.emod_nonneg x (show (s : ℤ) ≠ 0 by omega)
  have hy := Int.emod_nonneg y (show (s : ℤ) ≠ 0 by omega)
  omega

abbrev Color := Fin 3 → Fin 3

/-- Color the blocks, not the sites within a block. -/
def color (b : Site) : Color := fun j => residue (by decide : 0 < 3) (b j)

theorem coord_separation {s : ℕ} (hs : 0 < s) {x y : ℤ}
    (hne : x / (s : ℤ) ≠ y / (s : ℤ))
    (he : (x / (s : ℤ)) % 3 = (y / (s : ℤ)) % 3) :
    2 * s ≤ (x - y).natAbs := by
  have hs' : (0 : ℤ) < s := by omega
  have hx := Int.emod_add_mul_ediv x (s : ℤ)
  have hy := Int.emod_add_mul_ediv y (s : ℤ)
  have hx₀ := Int.emod_nonneg x hs'.ne'
  have hy₀ := Int.emod_nonneg y hs'.ne'
  have hx₁ := Int.emod_lt_of_pos x hs'
  have hy₁ := Int.emod_lt_of_pos y hs'
  have hd : x / (s : ℤ) + 3 ≤ y / (s : ℤ) ∨ y / (s : ℤ) + 3 ≤ x / (s : ℤ) := by omega
  rcases hd with h | h <;>
    have hh := mul_le_mul_of_nonneg_left h hs'.le <;>
    rw [mul_add] at hh <;> omega

theorem separation {s : ℕ} (hs : 0 < s) {x y : Site}
    (hne : index s x ≠ index s y) (he : color (index s x) = color (index s y)) :
    2 * s ≤ latticeRadius (x - y) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hc := residue_eq (by decide : 0 < 3) (congrFun he j)
  exact (coord_separation hs (x := x j) (y := y j) hj hc).trans
    (IsingI.Harnack.coord_bound (x - y) j)

variable {I : Type*} [Fintype I] (a : I → Site) (s : ℕ)

/-- Only occupied blocks need indices. -/
def blocks : Finset Site := Finset.univ.image (fun i => index s (a i))

def coloring : Coloring I Color ↥(blocks a s) where
  sites c b := Finset.univ.filter fun i => color (index s (a i)) = c ∧ index s (a i) = b.val
  cover i := by
    refine ⟨(color (index s (a i)), ⟨index s (a i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩),
      by simp, ?_⟩
    rintro ⟨c, b⟩ h
    have he := (Finset.mem_filter.mp h).2
    exact Prod.ext he.1.symm (Subtype.ext he.2.symm)

theorem mem_sites {c : Color} {b : ↥(blocks a s)} {i : I} :
    i ∈ (coloring a s).sites c b ↔ color (index s (a i)) = c ∧ index s (a i) = b.val := by
  simp [coloring]

theorem separated (hs : 0 < s) {c : Color} {b b' : ↥(blocks a s)} (hb : b' ≠ b)
    {i j : I} (hi : i ∈ (coloring a s).sites c b') (hj : j ∈ (coloring a s).sites c b) :
    2 * s ≤ latticeRadius (a j - a i) := by
  obtain ⟨hi₁, hi₂⟩ := (mem_sites a s).mp hi
  obtain ⟨hj₁, hj₂⟩ := (mem_sites a s).mp hj
  refine separation hs (fun h => hb (Subtype.ext ?_)) (hj₁.trans hi₁.symm)
  exact hi₂.symm.trans (h.symm.trans hj₂)

/-- Remainders modulo s identify sites inside one block. -/
theorem card_sites (hs : 0 < s) (ha : Function.Injective a) (c : Color)
    (b : ↥(blocks a s)) : #((coloring a s).sites c b) ≤ s ^ 3 := by
  let U := (coloring a s).sites c b
  let code := fun i : ↥U => fun k : Fin 3 => residue hs (a i.val k)
  have he : Function.Injective code := by
    intro i j h
    have hi := ((mem_sites a s).mp i.property).2
    have hj := ((mem_sites a s).mp j.property).2
    apply Subtype.ext
    apply ha
    funext k
    have hr := residue_eq hs (congrFun h k)
    have hd : a i.val k / (s : ℤ) = a j.val k / (s : ℤ) :=
      congrFun (hi.trans hj.symm) k
    have h₁ := Int.emod_add_mul_ediv (a i.val k) (s : ℤ)
    have h₂ := Int.emod_add_mul_ediv (a j.val k) (s : ℤ)
    rw [hr, hd] at h₁
    exact h₁.symm.trans h₂
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, U] using
    Fintype.card_le_of_injective code he

end UniqueCFT.Observation.Signal.GridColor
end
