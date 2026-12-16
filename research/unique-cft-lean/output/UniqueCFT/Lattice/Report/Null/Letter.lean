module

public import UniqueCFT.Lattice.Report.Gauge.Shell
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single coarse letter affects an arbitrary bounded exterior spin
test only through the screening cost of a shell around that letter.
The common probability of every other letter cancels exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Mixing Gauge Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s k m : ℕ} {S T : Finset Site} {j : Site} {G : Reading} {B : ℝ}

theorem letter_region (hj : j ∈ box k) (m : ℕ) : around j m ⊆ box (k+m) := by
  intro i hi
  have h := radius_triangle i j 0
  rw [sub_zero,sub_zero] at h
  have := mem_box_iff_latticeRadius_le.mp hj
  have := mem_around.mp hi
  exact mem_box_iff_latticeRadius_le.mpr (by omega)

theorem spin_erase (W : Allowed P s) (x : Site → P.menu.A)
    (hj : j ∈ S) (hs : around j m ⊆ S) (hd : Disjoint T (region s (around j m)))
    (hg : SpinLocal T G) (hB : 0 ≤ B) (hb : ∀ σ, |G σ| ≤ B) :
    |weightedMean ν (Instrument.likelihood W.copies S x) G -
      weightedMean ν (Instrument.likelihood W.copies (S.erase j) x) G| ≤
      B * ((6/P.menu.floor) * flux m) := by
  let K : Tags P s := fun _ => W
  let X := Gauge.record K x (S.erase j)
  let F := Gauge.atom W j (x j)
  have hx := record_positive K x (S.erase j)
  have hf := atom_positive W j (x j)
  have h₁ : Contrast ν X F T (3 * flux m) := by
    have ht := contrast_front K x (Positive.const ∅ zero_lt_one)
      (Finset.disjoint_empty_left _) (Finset.notMem_erase j S)
      (Finset.erase_subset_erase _ hs) hd hf.support (fun σ => by
        rw [abs_of_pos (hf.pos σ)]; exact atom_upper W j (x j) σ)
    simpa only [one_mul] using ht
  have h₂ := h₁.scale hg hB hb
  have hr : (fun σ => X σ * F σ) = Instrument.likelihood W.copies S x :=
    funext fun σ => record_erase K x hj σ
  have ha : P.menu.floor / 2 ≤ weightedMean ν X F :=
    hx.le_mean ν hf.support (atom_lower W j (x j))
  have hp := half_pos P.menu.pos
  rw [cov_factor ν hx hf G,abs_mul,abs_of_pos (hp.trans_le ha)] at h₂
  rw [← hr]
  apply le_of_mul_le_mul_left _ hp
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (h₂.trans_eq ?_)
  have hm := P.menu.pos
  field_simp
  ring

theorem spin_letter (W : Allowed P s) (x y : Site → P.menu.A)
    (hj : j ∈ box k) (hs : box (k+m) ⊆ S) (hxy : ∀ l, l ≠ j → x l = y l)
    (hd : Disjoint T (region s (box (k+m))))
    (hg : SpinLocal T G) (hB : 0 ≤ B) (hb : ∀ σ, |G σ| ≤ B) :
    |weightedMean ν (Instrument.likelihood W.copies S x) G -
      weightedMean ν (Instrument.likelihood W.copies S y) G| ≤
      B * ((12/P.menu.floor) * flux m) := by
  have hi := letter_region hj m
  have hj' : j ∈ S := hs (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hj).trans (Nat.le_add_right _ _)))
  have he : Instrument.likelihood W.copies (S.erase j) x =
      Instrument.likelihood W.copies (S.erase j) y := by
    funext σ
    exact Finset.prod_congr rfl fun i hi =>
      congrArg ((W.copies i).kernel σ).mass (hxy i (Finset.mem_erase.mp hi).1)
  have hstep := spin_erase (B := B) (G := G) (T := T) W (m := m) (j := j) (S := S)
  have hx := hstep x hj' (hi.trans hs) (hd.mono_right (region_mono s hi)) hg hB hb
  have hy := hstep y hj' (hi.trans hs) (hd.mono_right (region_mono s hi)) hg hB hb
  rw [he] at hx
  rw [abs_sub_comm] at hy
  exact (abs_sub_le _ _ _).trans ((add_le_add hx hy).trans_eq (by ring))

end UniqueCFT.Report.Null
end
