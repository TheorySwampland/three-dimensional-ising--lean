module

public import UniqueCFT.Analysis.Rigidity.Profile.Refine
import Mathlib.Tactic.Linarith

/-! Bounded offsets of a nested sequence of grid cells are stable under
passing to a parent. A finite stencil at the next finer level still
lies at bounded distance from the selected cell there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι J : Type*} {m n b : ℕ} {x y z w : Grid ι}

def Band (m : ℕ) (x y : Grid ι) : Prop := ∀ i, x i - m ≤ y i ∧ y i ≤ x i + m

theorem Band.refl (m : ℕ) (x : Grid ι) : Band m x x := by
  intro i
  constructor <;> omega

theorem Band.extend (h : Band m x y) (hz : Block n y z) : Band (m+n) x z := by
  intro i
  obtain ⟨ha,hb⟩ := h i
  obtain ⟨hc,hd⟩ := hz i
  constructor <;> omega

theorem Band.parent (hb : 2 ≤ b) (hx : Block (b-1) (b • x) z) (hy : Band m z y) :
    ∃ u, Band m x u ∧ Block b (b • u) y := by
  let u : Grid ι := fun i => y i / (b : ℤ)
  have hp : (0:ℤ) < b := by omega
  refine ⟨u,fun i => ?_,fun i => ?_⟩
  · have hi := hx i
    simp only [Pi.smul_apply] at hi
    rw [nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hi
    have hm : (m:ℤ) ≤ m*(b:ℤ) := le_mul_of_one_le_right (by omega) (by omega)
    obtain ⟨hl,hu⟩ := hy i
    constructor
    · apply (Int.le_ediv_iff_mul_le hp).mpr
      linarith only [hi.1,hm,hl]
    apply Int.lt_add_one_iff.mp
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    linarith only [hi.2,hm,hu]
  simp only [Pi.smul_apply,u]
  rw [nsmul_eq_mul,mul_comm]
  refine ⟨Int.ediv_mul_le _ hp.ne',?_⟩
  have hh := (Int.ediv_lt_iff_lt_mul hp).mp (Int.lt_add_one_iff.mpr (le_refl (y i / (b:ℤ))))
  rw [add_mul,one_mul] at hh
  exact hh.le

theorem Band.fine (h : Band m x y) (hx : Block (b-1) (b • x) z)
    (hw : Block n (b • y) w) : Band (b*m+b+n) z w := by
  intro i
  have hi := (hx.mono (Nat.sub_le b 1)) i
  have hj := hw i
  simp only [Pi.smul_apply] at hi hj
  rw [nsmul_eq_mul] at hi hj
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  have hp : (0:ℤ) ≤ b := by omega
  have h₁ := mul_le_mul_of_nonneg_left (h i).1 hp
  have h₂ := mul_le_mul_of_nonneg_left (h i).2 hp
  have hm : (0:ℤ) ≤ n := by omega
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,h₁,h₂,hp,hm]

/-- Several chains may be estimated with the same constants. -/
structure Tower (ι J : Type*) (b : ℕ) where
  node : J → ℕ → Grid ι
  base : 2 ≤ b
  nested : ∀ j n, Block (b-1) (b • node j n) (node j (n+1))

end UniqueCFT.Rigidity.Profile
end
