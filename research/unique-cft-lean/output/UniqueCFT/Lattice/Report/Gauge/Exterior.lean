module

public import UniqueCFT.Lattice.Report.Gauge.Coarse
public import UniqueCFT.Lattice.Report.ReverseBuffer
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut

/-! Exchange on a finite fine exterior. For a changed fine letter we
screen at the coarse center or in a box around the changed letter.
Only the inner half of the finite exterior is changed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

open IsingI.Harnack (radius_triangle radius_symm)

abbrev layer (n j k : ℕ) := box k \ box (n * (j+2))

theorem layer_away (hs : 0 < s) (hn : 0 < n) (j k : ℕ) :
    Disjoint (region s (layer n j k)) (region (s*n) (box j)) :=
  Finset.disjoint_left.mpr (buffer_disjoint hs hn (Outside.cube _ |>.avoids k))

theorem depth_inside (n : ℕ) (hz : z ∈ box k) :
    around z (depth (2*n) z) ⊆ box (2*k) := by
  intro i hi
  have ht := radius_triangle i z 0
  rw [sub_zero,sub_zero] at ht
  have hu := mem_around.mp hi
  have he := mem_box_iff_latticeRadius_le.mp hz
  have hd : depth (2*n) z ≤ latticeRadius z := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  apply mem_box_iff_latticeRadius_le.mpr
  omega

theorem depth_outside (hn : 0 < n) (h : j < depth (2*n) z) :
    Disjoint (around z (depth (2*n) z)) (box (n*(j+2))) := by
  have hh : depth (2*n) z + 2 ≤ latticeRadius z / (2*n) := by unfold depth at *; omega
  have hu := (Nat.mul_le_mul_left (2*n) hh).trans (Nat.mul_div_le _ _)
  have hb := Nat.mul_le_mul_left n (show j+2 ≤ depth (2*n) z + 2 by omega)
  have hv := Nat.le_mul_of_pos_left (depth (2*n) z + 2) hn
  rw [Nat.mul_assoc] at hu
  apply Finset.disjoint_left.mpr
  intro i hi he
  have ht := radius_triangle z i 0
  rw [sub_zero,sub_zero,radius_symm] at ht
  have := mem_around.mp hi
  have := mem_box_iff_latticeRadius_le.mp he
  omega

theorem contrast_layer (hs : 0 < s) (hn : 0 < n) (K : Tags P s) (V : Allowed P (s*n))
    (x y : Site → P.menu.A) (hz : z ∈ layer n j k)
    (hf : Positive (cell (s*n) 0) F) (hu : ∀ σ, F σ ≤ 1) :
    Contrast ν (fun σ => Instrument.likelihood V.copies (collar j) x σ *
      record K y ((layer n j (2*k)).erase z) σ) F (cell s z)
        (min (loss (2*n) z) (3*flux j)) := by
  let I := (layer n j (2*k)).erase z
  have hd : Disjoint (region s I) (region (s*n) (box j)) :=
    (layer_away hs hn j (2*k)).mono_left (region_mono s (Finset.erase_subset _ _))
  have he : Disjoint (cell s z) (region (s*n) (box j)) :=
    (layer_away hs hn j k).mono_left (region_cell s hz)
  have front (a : ℕ) (ha : a ≤ j) :
      Contrast ν (fun σ => Instrument.likelihood V.copies (collar j) x σ *
        record K y I σ) F (cell s z) (3*flux a) := by
    have hb := region_mono (s*n) (boxes ha)
    have h0 : 0 ∉ collar j := Finset.notMem_erase _ _
    have hi : collar a ⊆ collar j := Finset.erase_subset_erase _ (boxes ha)
    have hc := contrast_box (fun _ => V) x (record_positive K y I) (hd.mono_right hb)
      h0 hi (he.mono_right hb) hf.support (fun σ => by rw [abs_of_pos (hf.pos σ)]; exact hu σ)
    simp only [record_const] at hc
    simpa only [mul_comm (Instrument.likelihood V.copies _ _ _) (record K y I _)] using hc
  have back : Contrast ν (fun σ => Instrument.likelihood V.copies (collar j) x σ *
      record K y I σ) F (cell s z) (loss (2*n) z) := by
    rcases le_or_gt (depth (2*n) z) j with h|h
    · exact front _ h
    have h₁ := depth_inside n (Finset.sdiff_subset hz)
    have h₂ := depth_outside hn h
    have h₃ : Disjoint (region s (around z (depth (2*n) z))) (region (s*n) (box j)) :=
      Finset.disjoint_left.mpr (buffer_disjoint hs hn h₂)
    refine contrast_back K y (record_positive (fun _ => V) x (collar j))
      (h₃.symm.mono_left (region_mono _ (collar_subset _))) (Finset.notMem_erase _ _) ?_
      (h₃.symm.mono_left (region_cell _ (zero_mem j))) hf hu
    intro i hi
    obtain ⟨hi,hr⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨hi,Finset.mem_sdiff.mpr
      ⟨h₁ hr,Finset.disjoint_left.mp h₂ hr⟩⟩
  exact fun G hg hb => le_min (back G hg hb) (front j le_rfl G hg hb)

end UniqueCFT.Report.Gauge
end
