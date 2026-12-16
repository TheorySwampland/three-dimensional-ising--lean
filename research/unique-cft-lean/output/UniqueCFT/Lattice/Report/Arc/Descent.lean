module

public import UniqueCFT.Lattice.Report.Arc.Root
public import UniqueCFT.Lattice.Report.Arc.Primitive

/-! A translation invariant marked coordinate that kills the
constant reading descends to conditional ratios. Each real component
differs from the ordered density by a constant and three coboundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open Radial (Space Weight)
open scoped TensorProduct

variable {Y A H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup H] [Module A H]
    [Fintype Y] {w : Weight} {a : Y}
    {L : A ⊗[ℝ] ↥(localized Y) →ₗ[A] H}
    {V : A ⊗[ℝ] ↥(localized Y)} {q : A ⊗[ℝ] Space Y}

theorem root_gap (a : Y) (f : ↥(localized Y)) {r C : ℝ}
    (hf : Projection.Decay r C f.val) (hw : w.value^2*r < 1) :
    ∃ Z : Fin 3 → ↥(localized Y),
      f - f.val (fun _ => a) • one Y - root w a (Projection.bracket w a f.val) =
        ∑ i, (shiftMap Y (axis i) (Z i) - Z i) := by
  let Z (i : Fin 3) : ↥(localized Y) :=
    ⟨Path.primitive a f.val i,Path.rapid (Path.series_bound hf hw a i)⟩
  refine ⟨Z,Subtype.ext (funext fun x => ?_)⟩
  rw [Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_smul,Pi.sub_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,show (one Y).val x = 1 from rfl,mul_one,
    Submodule.coe_sum,Finset.sum_apply]
  exact Path.primitive_gap hf hw a x

theorem root_descend (hL : L (unit A Y) = 0)
    (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x) (a : Y)
    (c : A) (f : ↥(localized Y)) {r C : ℝ} (hf : Projection.Decay r C f.val)
    (hw : w.value^2*r < 1) :
    L (c ⊗ₜ[ℝ] root w a (Projection.bracket w a f.val)) = L (c ⊗ₜ[ℝ] f) := by
  have hu (b : A) : L (b ⊗ₜ[ℝ] one Y) = 0 := by
    rw [tmul_eq_smul_one_tmul,map_smul,show L (1 ⊗ₜ[ℝ] one Y) = 0 from hL,smul_zero]
  obtain ⟨Z,hZ⟩ := root_gap a f hf hw
  have he := congrArg (fun F => L (c ⊗ₜ[ℝ] F)) hZ
  change L (c ⊗ₜ[ℝ] (_ - _ - _)) = L (c ⊗ₜ[ℝ] ∑ i, _) at he
  rw [tmul_sub,tmul_sub,← smul_tmul,map_sub,map_sub,hu,sub_zero,tmul_sum,map_sum] at he
  have hz (i : Fin 3) : L (c ⊗ₜ[ℝ] (shiftMap Y (axis i) (Z i)-Z i)) = 0 := by
    rw [tmul_sub,map_sub,← shift_tmul,ht,sub_self]
  simp only [hz,Finset.sum_const_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem Represents.descend [FiniteDimensional ℝ A] (h : Represents w a V q)
    (hL : L (unit A Y) = 0) (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x) :
    L ((root w a).baseChange A q) = L V := by
  let b := Module.finBasis ℝ A
  rw [← reassemble b ((root w a).baseChange A q),← reassemble b V,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨r,C,hw,hf,hq⟩ := h (b.coord i)
  rw [coefficient_baseChange,← hq]
  exact root_descend hL ht a (b i) _ hf hw

end UniqueCFT.Report.Arc
end
