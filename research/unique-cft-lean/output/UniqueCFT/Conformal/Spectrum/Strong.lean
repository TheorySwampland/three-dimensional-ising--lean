module

public import UniqueCFT.Conformal.Spectrum.Weak

/-! A field resolvent commutes weakly with every spacelike separated
letter. First test on the two opposite shifted ranges. Both ranges are
total in energy graph norm. The resulting identity on real words
implies invariance of the full closed field graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.WightmanAxiom QFTModel.Ising3D Diamond.Domain Entropy.PulseWord.Algebra
open scoped InnerProductSpace ComplexConjugate

variable {R : WightmanFamily 2} {f g : RealTest} {t : ℝ}

namespace Regular

variable (F : Regular R f) (G : Regular R g) (h : Separated f g)
    (ht : 1 ≤ |t|) (hc : 2 * F.C < |t|)

include ht in
theorem resolvent_shifted {x : space R} (hx : x ∈ hot R) :
    resolvent R f t (F.shifted t x) = x :=
  resolvent_apply F.essential ht (F.hot_graph hx)

include G h ht in
theorem shifted_pair {x y : space R} (hx : x ∈ hot R) (hy : y ∈ hot R) :
    ⟪resolvent R f t (F.shifted t x),G.value (F.shifted (-t) y)⟫_ℂ =
      ⟪G.value (F.shifted t x),resolvent R f (-t) (F.shifted (-t) y)⟫_ℂ := by
  rw [F.resolvent_shifted ht hx,F.resolvent_shifted (t := -t) (by rwa [abs_neg]) hy,
    ← G.symmetric (hot_mem hx) (F.shifted_mem hy),
    G.symmetric (F.shifted_mem hx) (hot_mem hy),shifted,shifted,
    ← F.hot_eq hx,← F.hot_eq hy,inner_add_right,inner_add_left,
    inner_smul_left,inner_smul_right,offset_neg,offset_conj,
    F.weak G h (hot_mem hx) (hot_mem hy),G.symmetric (hot_mem hx) (hot_mem hy)]

include G h ht hc in
theorem resolvent_pair {x y : space R} (hx : x ∈ (clock R).generatorDomain)
    (hy : y ∈ (clock R).generatorDomain) :
    ⟪resolvent R f t x,G.value y⟫_ℂ =
      ⟪G.value x,resolvent R f (-t) y⟫_ℂ := by
  refine (controlled_clm _).shifted G.controlled F hc (fun u hu => ?_) hx
  rw [← inner_conj_symm,← inner_conj_symm (G.value (F.shifted t u))]
  apply congrArg (starRingEnd ℂ)
  refine G.controlled.shifted (controlled_clm _) F (t := -t) (by rwa [abs_neg]) (fun v hv => ?_) hy
  exact (inner_conj_symm ..).symm.trans
    ((congrArg (starRingEnd ℂ) (F.shifted_pair G h ht hu hv)).trans (inner_conj_symm ..))

include G h ht hc in
theorem weak_resolvent : Weak R g (resolvent R f t) := by
  intro u v
  have he := F.resolvent_pair G h ht hc
    (vector_mem_generatorDomain R Diamond.time v) (vector_mem_generatorDomain R Diamond.time u)
  rw [G.testField.acts,G.testField.acts,← adjoint_resolvent F.essential ht,
    ContinuousLinearMap.adjoint_inner_right] at he
  exact he

include G h ht hc in
theorem strong_resolvent {z : Double.Space (space R)} (hz : z ∈ graph R g) :
    Double.diag (resolvent R f t) z ∈ graph R g :=
  G.essential.strong (F.weak_resolvent G h ht hc) hz

end Regular
end UniqueCFT.GNS.Spectrum.Edge
end
