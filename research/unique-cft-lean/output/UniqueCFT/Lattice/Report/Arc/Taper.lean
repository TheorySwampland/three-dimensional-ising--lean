module

public import UniqueCFT.Lattice.Report.Arc.Cells
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A finite radial cutoff at each coarse scale. Translating by a
fixed real vector covers both an integral lattice difference and the
fractional offset within one report cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Rigidity.Profile Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_cast mem_box_iff_latticeRadius_le)
open scoped Topology

abbrev Position := Rigidity.Profile.Vector

theorem real_norm (z : Site) : ‖realPoint z‖ = (latticeRadius z : ℝ) := by
  have he : realPoint z = latticePoint 1 z := by ext i; simp [realPoint,latticePoint]
  rw [he,latticeRadius_cast]
  rfl

theorem real_add (z w : Site) : realPoint (z+w) = realPoint z + realPoint w := by
  ext i
  simp [realPoint]

theorem real_neg (z : Site) : realPoint (-z) = -realPoint z := by
  ext i
  simp [realPoint]

variable {n : ℕ} (hn : 2 ≤ n)

include hn in
theorem scale_pos (j : ℕ) : 0 < (n:ℝ)^j := pow_pos (base_pos hn) _

include hn in
theorem scale_large (A : ℝ) : ∀ᶠ j : ℕ in atTop, A ≤ (n:ℝ)^j :=
  (tendsto_pow_atTop_atTop_of_one_lt (base_one hn)).eventually (eventually_ge_atTop A)

include hn in
theorem finite_taper (j : ℕ) (u : Position) :
    (Function.support fun z : Site =>
      radialCut (((n:ℝ)^j)⁻¹ • (realPoint z+u))).Finite := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(n:ℝ)^j + ‖u‖)
  refine (box k).finite_toSet.subset ?_
  intro z hz
  have hs : ‖realPoint z+u‖ ≤ 2*(n:ℝ)^j := le_of_not_gt fun h =>
    hz (radialCut_cutoff.far (scale_pos hn _) h)
  have hr := norm_sub_le (realPoint z+u) u
  rw [add_sub_cancel_right,real_norm z] at hr
  exact mem_box_iff_latticeRadius_le.mpr (Nat.cast_le (α := ℝ) |>.mp
    (hr.trans ((add_le_add hs le_rfl).trans hk.le)))

def taper (j : ℕ) (u : Position) : Site →₀ ℝ :=
  Finsupp.ofSupportFinite _ (finite_taper hn j u)

theorem taper_apply (j : ℕ) (u : Position) (z : Site) :
    taper hn j u z = radialCut (((n:ℝ)^j)⁻¹ • (realPoint z+u)) := rfl

theorem taper_bound (j : ℕ) (u : Position) (z : Site) : |taper hn j u z| ≤ 1 :=
  radialCut_bound _

theorem taper_one (u : Position) (z : Site) :
    ∀ᶠ j : ℕ in atTop, taper hn j u z = 1 := by
  filter_upwards [scale_large hn ‖realPoint z+u‖] with j hj
  exact radialCut_cutoff.near (scale_pos hn j) hj

theorem taper_limit (u : Position) (z : Site) :
    Tendsto (fun j => taper hn j u z) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((taper_one hn u z).mono fun _ h => h.symm)

theorem taper_shift (j : ℕ) (s z : Site) :
    taper hn j (realPoint s) z = taper hn j 0 (z+s) := by
  rw [taper_apply,taper_apply,real_add,add_zero]

theorem taper_cell (j : ℕ) (s : Site) :
    cellWeight (show 0 < n by omega) (taper hn (j+1) 0) s =
      taper hn j ((n:ℝ)⁻¹ • realPoint s) := by
  ext z
  have hp := base_pos hn
  rw [cellWeight_apply,taper_apply,taper_apply,real_add,realPoint_smul,add_zero,pow_succ,
    mul_inv,smul_add,smul_add,smul_smul,smul_smul,inv_mul_cancel_right₀ hp.ne']

end UniqueCFT.Report.Arc
end
