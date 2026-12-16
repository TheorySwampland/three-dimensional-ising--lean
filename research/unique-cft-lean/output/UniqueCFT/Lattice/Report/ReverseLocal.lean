module

public import UniqueCFT.Lattice.Report.ReverseProject
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! Locality at fixed spins after conditioning the fine letters inside
a finite collection of whole coarse blocks. A one-cell collar suffices
for both parities of the block size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Mixing Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {s n k : ℕ} {z j x : Site}

theorem coarse_cover (hs : 0 < s) (hn : 0 < n) (hz : z ∈ box k)
    (hj : j ∈ Seam.cell n z) (hx : x ∈ Seam.cell s j) :
    x ∈ (box (k+1)).biUnion (Seam.cell (s*n)) := by
  let i := owner (s*n) x
  have hi : x ∈ Seam.cell (s*n) i := owner_mem (Nat.mul_pos hs hn) x
  refine Finset.mem_biUnion.mpr ⟨i, mem_box_iff_latticeRadius_le.mpr ?_, hi⟩
  have h₁ := (Seam.cell_bounds hi).2
  have h₂ := (Seam.cell_bounds hx).1
  have h₃ := Nat.mul_le_mul_left s (Seam.cell_bounds hj).1
  have h₄ := Nat.mul_le_mul_left (2*(s*n)) (mem_box_iff_latticeRadius_le.mp hz)
  have h₅ := Nat.le_mul_of_pos_right s hn
  have h₆ := Nat.mul_pos hs hn
  rw [← Nat.mul_assoc] at h₁ h₂
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_left_comm s 2,
    ← Nat.mul_assoc s n, ← Nat.mul_assoc] at h₃
  apply Nat.lt_succ_iff.mp
  apply Nat.lt_of_mul_lt_mul_left (a := 2*(s*n))
  rw [Nat.mul_succ, Nat.mul_succ]
  omega

theorem owner_box (hn : 0 < n) (hj : j ∈ box (n*k)) :
    owner n j ∈ box (k+1) := by
  have h₁ := (Seam.cell_bounds (owner_mem hn j)).2
  have h₂ := mem_box_iff_latticeRadius_le.mp hj
  apply mem_box_iff_latticeRadius_le.mpr
  apply Nat.lt_succ_iff.mp
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  rw [Nat.mul_succ, Nat.mul_succ]
  omega

namespace Update

variable {A B : Type} [Fintype A] [Fintype B] {c : Site → Site} (T : Update c A B)
    (K : Site → Instrument A) (a : A)

omit [Fintype A] in
theorem mem_inputs_iff {I X : Type} {g : I → X} (U : Update g A B) (j : I) (O : Finset X) :
    j ∈ U.inputs O ↔ ∃ i ∈ O, j ∈ U.active i :=
  Finset.mem_biUnion

theorem posteriorAt_local (J O : Finset Site) (y : Site → B) (f : (Site → A) → ℝ) :
    SpinLocal (J.biUnion fun j => (K j).sites) (T.posteriorAt K a J O y f) := by
  intro σ τ hστ
  have he := (Instrument.array (fun j : ↥J => K j.val)).kernel_eq (σ := σ) (τ := τ)
    (by
      intro x hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact hστ x (Finset.mem_biUnion.mpr ⟨i.val,i.property,hi⟩))
  unfold posteriorAt
  rw [he]

end Update

namespace Formula

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}
    (F : Formula φ r m) (hn : 0 < n) (t : ℝ) (H : A → ℝ)

theorem mem_inputs (j : Site) (O : Finset Site) :
    j ∈ (F.update hn t H).inputs O ↔ owner n j ∈ O := by
  rw [Update.mem_inputs_iff]
  constructor
  · rintro ⟨i,hi,hj⟩
    have he : j ∈ Seam.cell n i := hj
    rwa [owner_eq hn he]
  · exact fun h => ⟨_,h,owner_mem hn _⟩

theorem local_posterior (hs : 0 < s) (K : Site → Instrument A)
    (hk : ∀ i, (K i).sites ⊆ Seam.cell s i) (a : A)
    (k : ℕ) (y : Site → A) (f : (Site → A) → ℝ) :
    let T := F.update hn t H
    SpinLocal ((box (k+1)).biUnion (Seam.cell (s*n)))
      (T.posteriorAt K a (T.inputs (box k)) (box k) y f) := by
  intro T
  apply (T.posteriorAt_local K a _ _ _ _).mono
  intro x hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  exact coarse_cover hs hn ((F.mem_inputs hn t H i (box k)).mp hi) (owner_mem hn i) (hk i hx)

end Formula
end UniqueCFT.Report
end
