module

public import UniqueCFT.Lattice.Report.Arc.Balance
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact subtraction of the finitely supported inner windows. The
external series remains absolutely summable, including for overlapping
windows or empty index sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} {ι : Type*}

namespace Far

variable [Fintype ι]

def exterior (χ : Site →₀ ℝ) (y : ι → Site) (z : Site) : ℝ :=
  1 - ∑ i, χ (z - y i)

theorem translate_weight (χ : Site →₀ ℝ) (y : Site) (f : Site → ℝ) :
    HasSum (fun z => χ (z-y) * f z) (weigh χ (fun t => f (y+t))) := by
  apply (Equiv.addLeft y).hasSum_iff.mp
  simp only [Function.comp_def,Equiv.coe_addLeft,add_sub_cancel_left,weigh,smul_eq_mul]
  exact hasSum_sum_of_ne_finset_zero fun z hz => by
    rw [Finsupp.notMem_support_iff.mp hz,zero_mul]

theorem exterior_weight (χ : Site →₀ ℝ) (y : ι → Site) {f : Site → ℝ}
    (hf : Summable f) :
    HasSum (fun z => exterior χ y z * f z)
      ((∑' z, f z) - ∑ i, weigh χ (fun t => f (y i+t))) := by
  have ht := hasSum_sum (s := Finset.univ) (fun i _ => translate_weight χ (y i) f)
  refine (hf.hasSum.sub ht).congr_fun fun z => ?_
  rw [exterior,sub_mul,one_mul,Finset.sum_mul]

theorem exterior_split (χ : Site →₀ ℝ) (y : ι → Site) {f : Site → ℝ}
    (hf : Summable f) :
    (∑' z, f z) = (∑ i, weigh χ (fun t => f (y i+t))) + ∑' z, exterior χ y z * f z := by
  rw [(exterior_weight χ y hf).tsum_eq,add_sub_cancel]

end Far

end UniqueCFT.Report.Arc
end
