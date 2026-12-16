module

public import UniqueCFT.Lattice.Report.Arc.Ordered
public import UniqueCFT.Lattice.Report.Arc.RapidPrimitive
public import UniqueCFT.Lattice.Report.Response.Block.Mean

/-! Transfer of a translation invariant density marking through
one block. The factor is the exact number of fine sites of the
central coarse cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open Radial (Space Weight)
open scoped TensorProduct

variable {A H Y : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup H] [Module A H]
    {L : Local A Y →ₗ[A] H} {V I : Local A Y} {n : ℕ}
    {R : Module.End A (Local A Y)} {C : Module.End A H}

theorem read_transported (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x)
    (hc : ∀ x, L (R x) = C (L x)) (hi : L I = 0) :
    L (transported n R V I) = (n:A)^3 • C (L V) := by
  simp only [transported,map_add,hc,map_sum,ht,hi,add_zero,Finset.sum_const,
    Response.Block.cell_card,← Nat.cast_smul_eq_nsmul A,Nat.cast_pow]

variable [FiniteDimensional ℝ A] {a : Y}

theorem RapidZero.kill (h : RapidZero a V) (hL : L (unit A Y) = 0)
    (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x) : L V = 0 := by
  obtain ⟨c,Z,hZ⟩ := h.path
  have he := congrArg L hZ
  simpa only [map_sub,map_smul,hL,smul_zero,sub_zero,Arc.divergence,delta,map_sum,
    ht,sub_self,Finset.sum_const_zero] using he

variable [Fintype Y] {w : Weight} {q : A ⊗[ℝ] Space Y}

def marked (w : Weight) (a : Y) (L : Local A Y →ₗ[A] H) :
    A ⊗[ℝ] Space Y →ₗ[A] H := L.comp ((root w a).baseChange A)

theorem OrderedRatio.descend (h : OrderedRatio w a V q) (hL : L (unit A Y) = 0)
    (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x) :
    marked w a L q = L V :=
  (sub_eq_zero.mp ((map_sub L _ _).symm.trans (h.gap.kill hL ht))).symm

theorem Ratio.descend (h : Ratio w a V q) (hL : L (unit A Y) = 0)
    (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x) :
    marked w a L q = L V := h.ordered.descend hL ht

theorem OrderedRatio.transmit (h : OrderedRatio w a (transported n R V I) q)
    (hL : L (unit A Y) = 0) (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x)
    (hc : ∀ x, L (R x) = C (L x)) (hi : L I = 0) :
    marked w a L q = (n:A)^3 • C (L V) :=
  (h.descend hL ht).trans (read_transported ht hc hi)

theorem intertwine (D : Module.End A (A ⊗[ℝ] Space Y))
    (hL : L (unit A Y) = 0) (ht : ∀ (i : Site) x, L (shiftA A Y i x) = L x)
    (hc : ∀ x, L (R x) = C (L x))
    (hd : ∀ v, ∃ J : Local A Y, L J = 0 ∧
      OrderedRatio w a (transported n R ((root w a).baseChange A v) J) (D v)) :
    (marked w a L).comp D = ((n:A)^3 • C).comp (marked w a L) := by
  apply LinearMap.ext
  intro v
  obtain ⟨J,hJ,hv⟩ := hd v
  exact hv.transmit hL ht hc hJ

end UniqueCFT.Report.Arc
end
