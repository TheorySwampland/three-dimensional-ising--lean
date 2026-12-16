module

public import UniqueCFT.Lattice.Report.Polymer.Built
public import UniqueCFT.Lattice.Report.Speed.Source

/-! Transport the ordered rooted increments to hidden coarse cells.
Within a finite box the ordered increments require only a finite
collection of charged local functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

open Response.Block (owner)
open IsingI.Harnack (radius_symm radius_triangle)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open Radial (cut cut_eq shift past)

abbrev Reader (n : ℕ) (A : Type) (H : Site → Type) := ∀ j : Site, H (owner n j) → A

def collect (d : Reader n A H) (S : Finset Site) (o : A) (x : HiddenState H) : Site → A :=
  fun j => if j ∈ S then d j (x (owner n j)) else o

def probe (o : A) (x : Site → A) (i : Site) (b : A) :=
  Function.update (past o (shift i x)) 0 b

def increment (f : (Site → A) → ℂ) (o : A) (i : Site) (x : Site → A) :=
  f (probe o x i (x i)) - f (probe o x i o)

def score (f : (Site → A) → ℂ) (o : A) (S : Finset Site) (x : Site → A) :=
  ∑ i ∈ S, increment f o i x

omit [∀ i, Fintype (H i)] in
theorem probe_cut (d : Reader n A H) (o : A) (hi : i ∈ box m) (x : HiddenState H) (b : A) :
    cut o (2*m) (probe o (collect d (box m) o x) i b) =
      probe o (collect d (box m) o x) i b := by
  funext j
  by_cases h : j ∈ around 0 (2*m)
  · exact cut_eq _ _ h
  have he : j ≠ 0 := by
    intro e
    subst j
    exact h (mem_around.mpr (by
      rw [sub_self,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]
      exact Nat.zero_le _))
  have hh : j+i ∉ box m := by
    intro hj
    apply h
    have hh := radius_triangle (j+i) 0 i
    rw [add_sub_cancel_right,sub_zero,radius_symm 0 i,sub_zero] at hh
    have := mem_box_iff_latticeRadius_le.mp hi
    have := mem_box_iff_latticeRadius_le.mp hj
    apply mem_around.mpr
    rw [sub_zero]
    omega
  simp [cut,Radial.pin,Instrument.overwrite,h,probe,Function.update_of_ne he,past,
    shift,collect,hh]

omit [∀ i, Fintype (H i)] in
theorem Piece.effect (b : Piece A) (d : Reader n A H) (o : A) (I : Finset Site) (i : Site) :
    Density.Supported (footprint n b.sites i)
      (fun (_ : Site → A) x => increment b.value o i (collect d I o x)) := by
  intro _ _ x y _ hx
  have hs (j) (hj : j ∈ b.sites) : collect d I o x (j+i) = collect d I o y (j+i) := by
    have h₁ := hx _ (Finset.mem_image_of_mem (owner n)
      (Finset.mem_image_of_mem (fun j => j+i) hj))
    simp [collect,h₁]
  have he (t t' : A) (h : t = t') :
      b.value (probe o (collect d I o x) i t) = b.value (probe o (collect d I o y) i t') := by
    apply b.localize
    intro j hj
    by_cases hj' : j = 0
    · simp [probe,hj',h]
    simp [probe,hj',past,shift,hs j hj]
  exact congrArg₂ (· - ·) (he _ _ (by simpa using hs 0 b.root)) (he _ _ rfl)

theorem Piece.increment_bound (b : Piece A) (o : A) (i : Site) (x : Site → A) :
    ‖increment b.value o i x‖ ≤ 2*b.size :=
  (norm_sub_le _ _).trans ((add_le_add (b.norm _) (b.norm _)).trans_eq (two_mul _).symm)

omit [∀ i, Fintype (H i)] in
theorem score_sum [Fintype ι] (d : Reader n A H) (o : A) (x : HiddenState H) (P : ι → Piece A)
    {f : (Site → A) → ℂ} (h : ∀ a, ∑ k, (P k).value a = f (cut o (2*m) a)) :
    score f o (box m) (collect d (box m) o x) =
      ∑ k, ∑ i : ↥(box m), increment (P k).value o i.val (collect d (box m) o x) := by
  rw [Finset.sum_comm]
  unfold score
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [increment,Finset.sum_sub_distrib,h,probe_cut d o i.property]

end UniqueCFT.Report.Polymer
end
