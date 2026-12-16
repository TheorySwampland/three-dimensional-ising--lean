module

public import UniqueCFT.Lattice.Report.Null.Invisible
public import UniqueCFT.Lattice.Report.Null.Pair
public import UniqueCFT.Lattice.Report.Null.Test
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! Resampling the coarse box after the full reverse step erases
the fine interior. This holds for either parity of the block size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {f : (Site → P.menu.A) → ℝ}

theorem cell_inside (hn : 0 < n) {i : Site} (hi : i ∈ box (n*k)) :
    owner n i ∈ box k := by
  have h₁ := (Seam.cell_bounds (owner_mem hn i)).2
  have h₂ := mem_box_iff_latticeRadius_le.mp hi
  apply mem_box_iff_latticeRadius_le.mpr
  apply Nat.lt_succ_iff.mp
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  rw [Nat.mul_succ]
  omega

theorem resample_reverse (h : W.Follows V hn t) (a : P.menu.A)
    (k : ℕ) (hf : Continuous f) :
    resample V.conditional a (box k) (W.reverse hn t V.slot a f) =
      resample V.conditional a (box k)
        (W.reverse hn t V.slot a (resample W.conditional a (box (n*k)) f)) := by
  let _ : MeasurableSpace P.menu.A := ⊤
  have hp := project_continuous W a (box (n*k)) hf
  apply test V a (reverse_continuous h a hf) (reverse_continuous h a hp)
  intro O hO g hg
  obtain ⟨G,hG,he⟩ := reverse_pair h a hg
  rw [he _ hf,he _ hp]
  refine (exterior_mean W a ?_ hG hf).symm
  refine Finset.disjoint_left.mpr fun i hi hk => ?_
  exact Finset.disjoint_left.mp hO
    (((P.menu.rule V.slot).mem_inputs hn t P.menu.mark i O).mp hi) (cell_inside hn hk)

theorem reverse_invisible (h : W.Follows V hn t) (a : P.menu.A)
    (hf : f ∈ invisible W.conditional a) :
    W.reverse hn t V.slot a f ∈ invisible V.conditional a := by
  obtain ⟨hc,hh⟩ := invisible_iff.mp hf
  refine ⟨reverse_continuous h a hc,fun d => ?_⟩
  obtain ⟨C,hC,hc'⟩ := hh d
  refine ⟨C,hC,fun k x => ?_⟩
  rw [resample_reverse h a k hc,mul_comm,← le_div_iff₀ (by positivity)]
  refine resample_le fun y => ?_
  have hp := project_continuous W a (box (n*k)) hc
  refine le_of_tendsto (reverse_limit h a hp y).abs (.of_forall fun _ => ?_)
  refine Law.abs_mean_bound _ fun _ => ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d)
    (abs_nonneg _)).trans (hc' (n*k) _)
  exact add_le_add_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left k hn)) _

end UniqueCFT.Report.Null
end
