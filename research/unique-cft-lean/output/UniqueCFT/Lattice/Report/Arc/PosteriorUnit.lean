module

public import UniqueCFT.Lattice.Report.Arc.PosteriorReverse
public import UniqueCFT.Lattice.Report.Arc.Divergence
public import UniqueCFT.Lattice.Report.Null.Orthogonal

/-! The actual posterior preserves the constant reading. A marked
readout in every non-vacuum sector therefore kills constants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial Filter
open scoped TensorProduct Classical

variable {Y A : Type} [CommRing A] [Algebra ℝ A] {B : Null.Base A}

theorem Posterior.Solved.reverse_unit [Fintype Y] [FiniteDimensional ℝ A]
    {n : ℕ} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}
    (h : Solved w a q T) : reverse w a q T (unit A Y) = unit A Y := by
  refine sub_eq_zero.mp (coefficient_ext _ fun l => ?_)
  refine Subtype.ext (funext fun x => ?_)
  have ht := h.limit (unit A Y) x x l
  have he : l (eval x (reverse w a q T (unit A Y))) = l 1 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr fun j => by simp [expect,mass_total])
  rw [← eval_coefficient,map_sub,map_sub,he,eval_unit,sub_self]
  rfl

variable {N H : Type} [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {D : Null.Mode A (A ⊗[ℝ] ↥(localized Y)) N H} {P : Null.System B D}

theorem readout_unit (m : Readout P) (hc : IsUnit (1-D.value))
    (hr : P.R (unit A Y) = unit A Y) : m.L (unit A Y) = 0 := by
  have hfix : m.C (m.L (unit A Y)) = m.L (unit A Y) := by rw [← m.LR,hr]
  have h (k : ℕ) : m.L (unit A Y) ∈ B.layer H k := by
    induction k with
    | zero => rw [Base.layer_zero]; exact Submodule.mem_top
    | succ k ih =>
      have he := m.Cbase.push ih
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,hfix] at he
      have hd : (1-D.value) • m.L (unit A Y) ∈ B.layer H (k+1) := by
        rw [sub_smul,one_smul]
        exact he
      have hp := (B.layer H (k+1)).smul_mem (↑hc.unit⁻¹ : A) hd
      rw [smul_smul,show (↑hc.unit⁻¹ : A) * (1-D.value) = 1 from hc.unit.inv_mul,one_smul] at hp
      exact hp
  simpa only [Base.layer_order,Submodule.mem_bot] using h B.order

end UniqueCFT.Report.Arc
end
