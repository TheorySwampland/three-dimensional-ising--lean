module

public import UniqueCFT.Lattice.Report.Insertion.Gain
public import UniqueCFT.Lattice.Report.Projection.Noise

/-! Spin averaging on the two sides of the true derivative.
The average fixes every admissible instrument direction, since its
kernel respects the simultaneous reversal of field and letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Lift
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {i : P.menu.I}
    {μ : FieldLaw} {K : Kernel P.menu.A} {Δ : ℝ} {hn : 0 < n}

namespace Radial.Step

variable (D : Step P n w a) (u : Space P.menu.A)

set_option synthInstance.maxHeartbeats 100000

def evenDerivative : Space P.menu.A →L[ℝ] Space P.menu.A :=
  (Projection.symmetry P w a).comp ((D.derivativeLimit u).comp (Projection.symmetry P w a))

def evenFixedPart : Space P.menu.A →L[ℝ] Space P.menu.A :=
  (Projection.symmetry P w a).comp ((D.fixedPart u).comp (Projection.symmetry P w a))

theorem evenDerivative_apply (v : Space P.menu.A) :
    D.evenDerivative u v =
      Projection.symmetry P w a (D.derivativeLimit u (Projection.symmetry P w a v)) := rfl

theorem evenFixedPart_apply (v : Space P.menu.A) :
    D.evenFixedPart u v =
      Projection.symmetry P w a (D.fixedPart u (Projection.symmetry P w a v)) := rfl

theorem evenDerivative_compact (hc : IsCompactOperator (D.derivativeLimit u)) :
    IsCompactOperator (D.evenDerivative u) :=
  (hc.comp_clm (Projection.symmetry P w a)).clm_comp (Projection.symmetry P w a)

end Radial.Step

namespace Projection

theorem signed_sym (L : Direction P i) : (signed L).sym = L := by
  have he : (signed L).sym.val = L.val := by
    funext y X
    change (L.val y X + L.val (P.menu.flip y) (-X))/2 = _
    rw [L.flip,add_self_div_two]
  exact (show ∀ (A B : Direction P i), A.val = B.val → A = B by
    rintro ⟨a,_,_,_,_⟩ ⟨b,_,_,_,_⟩ h
    cases h
    rfl) _ _ he

theorem symmetry_instrument (h : Fixed P i μ n hn Δ K) (w : Weight) (a : P.menu.A)
    (hw : w.value^2*ratio < 1) (L : Direction P i) :
    symmetry P w a (instrument h w a L) = instrument h w a L := by
  have he := symmetry_response h w a hw (signed L)
  rw [signed_sym] at he
  exact he

theorem observe_instrument (h : Fixed P i μ n hn Δ K) (w : Weight) (a : P.menu.A)
    (hw : w.value^2*ratio < 1) (L : Direction P i) :
    observe h w a (instrument h w a L) = 0 := erase_response h w a hw (signed L)

end Projection
end UniqueCFT.Report
end
