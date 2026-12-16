module

public import UniqueCFT.Lattice.Report.ReverseSplit
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Spin support of a remote test under the conditional reverse law.
One complete coarse layer absorbs the mismatch between successive
half-open block partitions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Filter Mixing Response.Block
open Instrument (likelihood likelihood_positive)
open BlockRule (interior)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} {J O : Finset Site} {n m : ℕ} {f : (↥J → A) → ℝ}

def remote (J : Finset Site) (n m : ℕ) : Finset ↥J :=
  Finset.univ.filter fun i => i.val ∉ box (n*(m+3))

def farSide (J : Finset Site) (n m : ℕ) : Finset ↥J :=
  (interior (fun i : ↥J => owner n i.val) (box (m+1)))ᶜ

theorem mem_band_iff {i : ↥J} :
    i ∈ interior (fun r : ↥J => owner n r.val) O ↔ owner n i.val ∈ O :=
  BlockRule.mem_interior

theorem remote_far (hn : 0 < n) (hf : Reads (remote J n m) f) :
    Reads (farSide J n m) f := by
  intro x y h
  apply hf
  intro i hi
  refine h i (Finset.mem_compl.mpr fun he => (Finset.mem_filter.mp hi).2 ?_)
  have hz := mem_box_iff_latticeRadius_le.mp (mem_band_iff.mp he)
  have hb := (Seam.cell_bounds (owner_mem hn i.val)).1
  have hc := Nat.mul_le_mul_left n hz
  apply mem_box_iff_latticeRadius_le.mpr
  rw [Nat.mul_add] at hc ⊢
  omega

theorem far_exterior {D : Finset Site} (hd : D ⊆ box (m+1)) (hf : Reads (farSide J n m) f) :
    Reads (interior (fun i : ↥J => owner n i.val) D)ᶜ f :=
  fun x y h => hf x y fun i hi => h i (Finset.mem_compl.mpr fun he =>
    Finset.mem_compl.mp hi (mem_band_iff.mpr (hd (mem_band_iff.mp he))))

theorem far_away {s : ℕ} (hs : 0 < s) (hn : 0 < n) {i : ↥J}
    (hi : i ∈ farSide J n m) {x : Site} (hx : x ∈ Seam.cell s i.val) :
    x ∉ (box m).biUnion (Seam.cell (s*n)) := by
  intro h
  obtain ⟨z,hz,hx'⟩ := Finset.mem_biUnion.mp h
  apply Finset.mem_compl.mp hi
  apply mem_band_iff.mpr
  apply mem_box_iff_latticeRadius_le.mpr
  have h₁ := (Seam.cell_bounds hx).2
  have h₂ := (Seam.cell_bounds hx').1
  have h₃ := Nat.mul_le_mul_left (s*n) (mem_box_iff_latticeRadius_le.mp hz)
  have h₄ := Nat.le_mul_of_pos_right s hn
  have h₅ := Nat.mul_le_mul_left s (Seam.cell_bounds (owner_mem hn i.val)).2
  have h₆ := Nat.mul_pos hs hn
  rw [Nat.mul_add, Nat.mul_left_comm s 2, ← Nat.mul_assoc s n,
    Nat.mul_left_comm s 2] at h₅
  apply Nat.lt_succ_iff.mp
  apply Nat.lt_of_mul_lt_mul_left (a := s*n)
  rw [Nat.mul_succ, Nat.mul_succ]
  omega

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) {f : (↥J → P.menu.A) → ℝ}

/-- At fixed spins, weight a finite coarse report by a fine-table test. -/
def cost (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A) (f : (↥J → P.menu.A) → ℝ)
    (σ : SpinConfiguration) : ℝ :=
  let T := (P.menu.rule i).update hn t P.menu.mark
  ((W.array J).kernel σ).mean (fun z => (T.compile J a).probability O x z * f z)

theorem cost_pos (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A) (hf : ∀ z, 0 < f z)
    (σ : SpinConfiguration) : 0 < W.cost hn t i a O x f σ :=
  Law.mean_pos _ (fun z => mul_pos (Finset.prod_pos fun _ _ => Law.positive _ _) (hf z))

theorem cost_local (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A) (hf : Reads (farSide J n m) f) :
    SpinLocal ((farSide J n m).biUnion (fun j => (W.copies j.val).sites))
      (W.cost hn t i a (O \ box (m+1)) x f) := by
  let T := ((P.menu.rule i).update hn t P.menu.mark).compile J a
  apply Instrument.array_local
  intro u v h
  refine congrArg₂ (· * ·) (T.probability_inside x _ u v ?_) (hf _ _ h)
  exact fun r hr => h r (Finset.mem_compl.mpr (fun he =>
    (Finset.mem_sdiff.mp (mem_band_iff.mp hr)).2 (mem_band_iff.mp he)))

end Allowed
end UniqueCFT.Report
end
