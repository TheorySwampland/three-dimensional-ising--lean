module

public import UniqueCFT.Lattice.Report.Arc.Far.InteriorBound
public import UniqueCFT.Lattice.Report.Arc.Far.Interior
public import UniqueCFT.Lattice.Report.Arc.Taper
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a fixed marker, combining its derivative with the inner
insertions costs at most the volume of the window times its
translation factor in the requested seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open Rigidity.Profile (base_one radialCut_cutoff)
open scoped Classical TensorProduct

variable {A B Y U : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ B] [AddCommGroup U] [Module ℝ U] {b : ℕ}

theorem total_window (p : ℕ) (X V : Local B Y) (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      total p (prod B Y X (insertions V (taper hb j 0))) ≤ C * ((b:ℝ)^j)^(3+p) := by
  obtain ⟨C,hC,ht⟩ := total_shift_product p X V
  refine ⟨125*C*3^p,by positivity,fun j => ?_⟩
  let r := (b:ℝ)^j
  let w := taper hb j 0
  have hr : 1 ≤ r := one_le_pow₀ (base_one hb).le
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hh (z : Site) (hz : z ∈ w.support) : (latticeRadius z:ℝ) ≤ 2*r := by
    have hn := Finsupp.mem_support_iff.mp hz
    by_contra! he
    have he' : 2*r < ‖Rigidity.Profile.realPoint z + 0‖ := by rw [add_zero,real_norm]; exact he
    exact hn (radialCut_cutoff.far hr' he')
  have hs : w.support ⊆ box (2*b^j) := by
    intro z hz
    exact mem_box_iff_latticeRadius_le.mpr (Nat.cast_le (α := ℝ) |>.mp
      (by push_cast; exact hh z hz))
  have hc : (w.support.card:ℝ) ≤ 125*r^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
    rw [show ((box (2*b^j)).card:ℝ) = (2*((2*b^j:ℕ):ℝ)+1)^3 from box_card_cast _]
    push_cast
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(2*r)+1)
      (show 2*(2*r)+1 ≤ 5*r by linarith only [hr]) 3).trans_eq (by ring)
  let F := fun z => prod B Y X (shiftA B Y z V)
  rw [insertions,weigh_linear,weigh]
  refine (total_sum_le p w.support (fun z => w z • F z)).trans ?_
  have hi (z : Site) (hz : z ∈ w.support) : total p (w z • F z) ≤ C * (3*r)^p := by
    rw [total_smul]
    refine (mul_le_of_le_one_left (total_nonneg _ _) (taper_bound hb _ _ _)).trans ?_
    exact (ht z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hh z hz,hr]) _) hC)
  refine (Finset.sum_le_sum hi).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  change 125*r^3*(C*(3*r)^p) = 125*C*3^p*r^(3+p)
  rw [mul_pow,pow_add]
  ring

theorem fixed_interior (D : Differential A B) (M : Mark A U →ₗ[A] Local A Y)
    (u : Mark A U) (V : Local B Y) (hb : 2 ≤ b) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      total p (interior D M u V (taper hb j 0)) ≤ C * ((b:ℝ)^j)^(3+p) := by
  obtain ⟨C,hC,ht⟩ := total_window p (D.project.toLinearMap.rTensor _ (M u)) V hb
  refine ⟨total p (D.dot.rTensor _ (M u)) + C,add_nonneg (total_nonneg _ _) hC,fun j => ?_⟩
  rw [interior_apply,add_mul]
  exact (total_add_le _ _ _).trans (add_le_add
    (le_mul_of_one_le_right (total_nonneg _ _) (one_le_pow₀ (one_le_pow₀ (base_one hb).le)))
    (ht j))

end UniqueCFT.Report.Arc.Far
end
