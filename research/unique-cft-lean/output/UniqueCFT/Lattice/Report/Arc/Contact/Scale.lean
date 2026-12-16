module

public import UniqueCFT.Lattice.Report.Arc.Far.Replace
public import UniqueCFT.Lattice.Report.Arc.Separation.Summable
public import UniqueCFT.Lattice.Report.Arc.Taper
import Mathlib.Tactic.Positivity

/-! Simultaneous control of the conditional radius and the translated
insertion. The scale charges all polynomial losses at their sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    {ι : Type*} {s : Scale ι} {k : ι → ℕ}

theorem project_rows (b : Null.Base B) (w : Weight) (a : Y) (q : B ⊗[ℝ] Space Y)
    (hk : Short s k) {X : ι → Local B Y} (hx : s.Rows X) :
    s.Rows (fun i => project b w a q (k i) (X i)) := by
  let e := Module.finBasis ℝ B
  let f := fun j i => project b w a q (k i) (e j ⊗ₜ[ℝ] coefficient (e.coord j) (X i))
  have hf (j) : s.Rows (f j) := by
    intro l p
    obtain ⟨d,C,_,hc⟩ := project_bound b w a q l (e j) p
    refine ((hx (e.coord j) d).left ((hk.succ.pow d).const_mul C)).le fun i => ?_
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact hc _ _
  refine (Scale.sum_rows Finset.univ hf).congr fun i => ?_
  simp only [f,← map_sum,reassemble]

abbrev Index := ℕ × Site

def radius (n : ℕ) (i : Index) := n^i.1 + latticeRadius i.2

def size (n : ℕ) : Scale Index := Far.lengthScale.pull (radius n)

theorem extent (n : ℕ) (i : Index) :
    (size n).extent i = 1+((n:ℝ)^i.1+(latticeRadius i.2:ℝ)) := by
  simp only [size,Scale.pull,Function.comp_apply,Far.lengthScale,radius,Nat.cast_add,Nat.cast_pow]

theorem short_radius (n : ℕ) : Short (size n) (radius n) := by
  refine Scale.coarse_iff.mpr ⟨1,1,zero_le_one,fun i => ?_⟩
  rw [pow_one,one_mul,Nat.abs_cast]
  exact le_add_of_nonneg_left zero_le_one

theorem short_box (n : ℕ) : Short (size n) (fun i => n^i.1) :=
  (short_radius n).mono fun _ => Nat.le_add_right _ _

theorem short_site (n : ℕ) : Short (size n) (fun i => latticeRadius i.2) :=
  (short_radius n).mono fun _ => Nat.le_add_left _ _

theorem short_coarse {s : Scale ι} (h : Short s k) : Short s.coarse k := h

theorem trim_near (n : ℕ) : near (size n) (fun i => radius n i / 4) := by
  refine ⟨4,by norm_num,fun i => ?_⟩
  change 1+(radius n i:ℝ) ≤ 4*(1+((radius n i / 4:ℕ):ℝ))
  have hh : 1+radius n i ≤ 4*(1+radius n i / 4) := by omega
  exact_mod_cast hh

end UniqueCFT.Report.Arc.Contact
end
