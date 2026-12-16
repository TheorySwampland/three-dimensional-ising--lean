module

public import UniqueCFT.Lattice.Report.Null.Mark
import Mathlib.RingTheory.Nilpotent.Basic

/-! Fix the basis of a marked level by requiring the readout to be
the identity on the original section. This change of coordinates
preserves the regularity of the readout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {B : Base A} {D : Mode A E N H} {P : System B D}

theorem Base.Small.nilpotent {Y : Module.End A H} (h : B.Small 1 Y) : IsNilpotent Y := by
  have hm (k : ℕ) : B.Small k (Y^k) := by
    induction k with
    | zero =>
      intro x
      rw [Base.layer_zero]
      exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ']
      exact h.comp ih
  exact ⟨B.order,(hm _).order_eq_zero⟩

theorem Readout.unit (q : Readout P) : IsUnit (q.L.comp D.U : Module.End A H) := by
  have h : B.Small 1 (q.L.comp D.U - (1 : Module.End A H)) := by
    intro y
    have ht := q.Lbase (D.U y)
    rw [LinearMap.sub_apply,D.section_eq] at ht
    exact ht
  simpa only [sub_add_cancel] using h.nilpotent.isUnit_add_one

theorem Regular.normalized (Q : Regular P) :
    ∃ m : Marker P, Q.good m.L ∧ ∀ y, m.L (D.U y) = y := by
  obtain ⟨q,hq⟩ := Q.exists_readout
  let T := q.L.comp D.U
  let J : Module.End A H := ↑q.unit.unit⁻¹
  have hj (y : H) : J (T y) = y := LinearMap.congr_fun q.unit.unit.inv_mul y
  have ht (y : H) : T (J y) = y := LinearMap.congr_fun q.unit.unit.mul_inv y
  let r : Readout P := {
    L := J.comp q.L
    C := J.comp (q.C.comp T)
    Lbase := by
      intro x
      have hx := (B.layer H 1).sub_mem (q.Lbase x) (q.Lbase (D.U (D.m x)))
      rw [LinearMap.sub_apply,LinearMap.sub_apply,D.section_eq,sub_sub_sub_cancel_right] at hx
      have hz := B.push J hx
      rw [map_sub,show q.L (D.U (D.m x)) = T (D.m x) from rfl,hj] at hz
      exact hz
    Cbase := by
      intro y
      have hy := B.push J (q.Cbase (T y))
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,hj] at hy
      exact hy
    Lσ := fun n => by rw [LinearMap.comp_apply,q.Lσ,map_zero]
    LR := fun x => by
      simp only [LinearMap.comp_apply,q.LR,ht]
  }
  obtain ⟨m,hm⟩ := r.exists_mark
  refine ⟨m,?_,?_⟩
  · rw [hm]
    exact Q.matrix hq J
  rw [hm]
  exact hj

end UniqueCFT.Report.Null
end
