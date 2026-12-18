module

public import StressTensor.Affine.Edge.Grid
import Mathlib.Data.Int.Interval

/-! Bounded strips around the coarse grid faces. A point outside these
strips cannot share a low block with any point across a coarse face.
No divisibility between the scales or alignment of the grids is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D
open UniqueCFT.Report.Response.Block (owner)
open IsingI.Harnack (coord_bound)

variable {D : Finset Site} {a o x : Site} {l w n : ℕ}

def floors (a : Site) (l n : ℕ) (o : Site) (d : Fin 3) : Finset ℤ :=
  let k := owner n (a-o) d
  Finset.Icc k (k + (l/n : ℕ) + 2)

theorem card_floors (a : Site) (l n : ℕ) (o : Site) (d : Fin 3) :
    (floors a l n o d).card = l/n + 3 := by
  unfold floors
  dsimp only
  rw [Int.card_Icc]
  generalize l/n = q
  omega

theorem floors_mem (h : Region D a l) (hn : 0 < n) (o : Site) (hx : x ∈ D) (d : Fin 3) :
    owner n (x-o) d ∈ floors a l n o d ∧ owner n (x-o) d + 1 ∈ floors a l n o d := by
  have hi := (h x).mp hx d
  have h₁ := start_le hn (a-o) d
  have h₂ := lt_end hn (a-o) d
  have h₃ := start_le hn (x-o) d
  have h₄ := lt_end hn (x-o) d
  rw [Pi.sub_apply] at h₁ h₂ h₃ h₄
  have ha : owner n (a-o) d ≤ owner n (x-o) d := by
    by_contra! hh
    have := start_gap n hh
    omega
  have hb : owner n (x-o) d ≤ owner n (a-o) d + (l/n : ℕ) + 1 := by
    by_contra! hh
    have hg := start_gap n hh
    have hq : (l:ℤ) < ((l/n:ℕ)+1:ℤ) * n := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (l/n))
    unfold start at h₂ h₃ hg
    linarith
  simp only [floors, Finset.mem_Icc]
  omega

def band (a : Site) (l n : ℕ) (o : Site) (w : ℕ) (d : Fin 3) : Finset ℤ :=
  (floors a l n o d).biUnion fun k =>
    Finset.Icc (o d + start n k - 2*w) (o d + start n k + 2*w)

theorem card_band (a : Site) (l n : ℕ) (o : Site) (w : ℕ) (d : Fin 3) :
    (band a l n o w d).card ≤ (l/n + 3)*(4*w + 1) := by
  rw [← card_floors a l n o d]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun k _ => ?_
  rw [Int.card_Icc]
  omega

def stripe (D : Finset Site) (a : Site) (l n : ℕ) (o : Site) (w : ℕ) (d : Fin 3) :
    Finset ↥D := Finset.univ.filter (fun i => i.val d ∈ band a l n o w d)

def bad (D : Finset Site) (a : Site) (l n : ℕ) (o : Site) (w : ℕ) : Finset ↥D :=
  Finset.univ.biUnion (stripe D a l n o w)

theorem good_owner (h : Region D a l) (hw : 0 < w) (hl : w ≤ l) (hn : 0 < n)
    {i j : ↥D} (he : cut D a hw hl i = cut D a hw hl j) (hg : i ∉ bad D a l n o w) :
    owner n (i.val - o) = owner n (j.val - o) := by
  funext d
  have hi : i.val d ∉ band a l n o w d := by
    intro hh
    exact hg (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hh⟩⟩)
  have hx := (coord_bound (i.val-j.val) d).trans_lt (cut_resolution h hw hl i j he)
  rw [Pi.sub_apply] at hx
  have h₁ := start_le hn (i.val - o) d
  have h₂ := lt_end hn (i.val - o) d
  have h₃ := start_le hn (j.val - o) d
  have h₄ := lt_end hn (j.val - o) d
  rw [Pi.sub_apply] at h₁ h₂ h₃ h₄
  obtain ⟨hf,hf'⟩ := floors_mem h hn o i.property d
  rcases lt_trichotomy (owner n (i.val-o) d) (owner n (j.val-o) d) with hlt | heq | hgt
  · have := start_gap n hlt
    exfalso
    refine hi (Finset.mem_biUnion.mpr ⟨_, hf', Finset.mem_Icc.mpr ?_⟩)
    rw [show ∀ k, start n (k+1) = start n k + n by intro k; unfold start; ring]
    omega
  · exact heq
  have := start_gap n hgt
  exfalso
  refine hi (Finset.mem_biUnion.mpr ⟨_, hf, Finset.mem_Icc.mpr ?_⟩)
  omega

end StressTensor.Affine.Edge
end
