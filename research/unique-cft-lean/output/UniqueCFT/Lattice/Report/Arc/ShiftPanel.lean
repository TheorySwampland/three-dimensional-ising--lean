module

public import UniqueCFT.Lattice.Report.Arc.OddPanel
public import UniqueCFT.Lattice.Report.Arc.Posterior
public import UniqueCFT.Lattice.Report.Null.Resampling.Displace
import Mathlib.Tactic.Abel

/-! A translation of a coarse observation moves an entire fine panel
by the corresponding integral block displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word insertAt place portion)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ} {k : Site}

theorem fine_width (n : ℕ) (i : Site) (hm : m+latticeRadius i ≤ j) :
    latticeRadius (n • i) + size n m ≤ size n j := by
  rw [Seam.radius_mul, size, size,←Nat.add_assoc,Nat.add_comm (n*latticeRadius i),
    ←Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _

theorem coarse_subset (i : Site) (hm : m+latticeRadius i ≤ j) :
    (box m).image (i+·) ⊆ box j := by
  intro k hk
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
  exact (place i (by rw [Nat.add_comm]; exact hm) ⟨l,hl⟩).property

omit [Fintype Y] in
theorem panel_portion (a : Y) (i : Site) (hm : m+latticeRadius i ≤ j)
    (z : Word Y (size n j)) (hk : k ∈ box m) :
    panel n m a (portion (n • i) (fine_width n i hm) z) k = panel n j a z (i+k) := by
  have ht : i+k ∈ box j := coarse_subset i hm (Finset.mem_image_of_mem _ hk)
  funext s
  rw [panel,panel,Update.fill,Update.fill,
    dite_eq_left (cell_in (Formula.offset n k s).property hk),
    dite_eq_left (cell_in (Formula.offset n (i+k) s).property ht),portion,
    Function.comp_apply]
  refine congrArg z (Subtype.ext ?_)
  change n • i + (s.val + n • k) = s.val + n • (i+k)
  rw [smul_add]
  abel

omit [Fintype Y] in
theorem panel_outside (a : Y) (ho : Odd n) (i : Site) (z : Word Y (size n j))
    (u : Word Y (size n m)) (hk : k ∉ (box m).image (i+·)) :
    panel n j a (insertAt (n • i) z u) k = panel n j a z k := by
  have ht : k-i ∉ box m := fun h => hk (Finset.mem_image.mpr ⟨_,h,add_sub_cancel i k⟩)
  funext s
  have he : (Formula.offset n k s).val - n • i = (Formula.offset n (k-i) s).val := by
    change s.val + n • k - n • i = s.val + n • (k-i)
    rw [smul_sub,add_sub_assoc]
  have hh := cell_out ho (Formula.offset n (k-i) s).property ht
  rw [←he] at hh
  rw [panel,panel,Update.fill,Update.fill]
  split
  · rw [insertAt,dite_eq_right hh]
  rfl

theorem likelihood_portion (a : Y) (T : Reading B n Y) (i : Site) (hm : m+latticeRadius i ≤ j)
    (x : Site → Y) (z : Word Y (size n j)) :
    likelihood a T j x z =
      (∏ k ∈ box j \ (box m).image (i+·), T.value (panel n j a z k) (x k)) *
      likelihood a T m (Projection.shift i x) (portion (n • i) (fine_width n i hm) z) := by
  rw [likelihood,likelihood,←Finset.prod_sdiff (coarse_subset i hm),
    Finset.prod_image (fun _ _ _ _ h => add_left_cancel h)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by rw [panel_portion a i hm z hk]; rfl)

theorem likelihood_exchange (a : Y) (T : Reading B n Y) (ho : Odd n) (i : Site)
    (hm : m+latticeRadius i ≤ j) (x : Site → Y) (z : Word Y (size n j))
    (u : Word Y (size n m)) :
    likelihood a T j x z * likelihood a T m (Projection.shift i x) u =
      likelihood a T j x (insertAt (n • i) z u) * likelihood a T m (Projection.shift i x)
        (portion (n • i) (fine_width n i hm) z) := by
  have he : (∏ k ∈ box j \ (box m).image (i+·),
        T.value (panel n j a (insertAt (n • i) z u) k) (x k)) =
      ∏ k ∈ box j \ (box m).image (i+·), T.value (panel n j a z k) (x k) :=
    Finset.prod_congr rfl fun _ hk => by rw [panel_outside a ho i z u (Finset.mem_sdiff.mp hk).2]
  rw [likelihood_portion a T i hm x z,likelihood_portion a T i hm x (insertAt (n • i) z u),
    Resampling.portion_insert,he,mul_right_comm]

end UniqueCFT.Report.Arc.Posterior
end
