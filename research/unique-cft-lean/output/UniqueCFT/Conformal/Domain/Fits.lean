module

public import UniqueCFT.Conformal.Domain.Axes

/-! Localization of a bounded algebra in an open set of translates.
The translated field and its adjoint are always translated by the same
unitary, including in the estimate on the commutant edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open QFTInfra.Foundation QFTInfra.WightmanAxiom Geometry.Wedge Filter
open scoped Topology

variable {R : WightmanFamily 2}
    {M N : VonNeumannAlgebra (GNS.space R)} {A : GNS.space R →L[ℂ] GNS.space R}

/-- A nonempty open set of translations putting the algebra M inside N. -/
def Fits (M N : VonNeumannAlgebra (GNS.space R)) : Prop :=
  ∃ x : Point 2, ∀ᶠ y in 𝓝 x, conjugate (GNS.translationUnitary R y) M ≤ N

namespace Fits

theorem translate (h : Fits M N) (z : Point 2) :
    Fits M (conjugate (GNS.translationUnitary R z) N) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨z+x, ?_⟩
  have ht : Tendsto (fun y => y - z) (𝓝 (z+x)) (𝓝 x) := by
    simpa only [add_sub_cancel_left, id_eq] using
      (show Tendsto (fun y => y - z) (𝓝 (z+x)) (𝓝 (z+x-z)) from tendsto_id.sub_const z)
  filter_upwards [ht.eventually hx] with y hy
  have he := conjugate_mono (GNS.translationUnitary R z) hy
  rwa [← conjugate_mul, ← GNS.translationUnitary_add, add_sub_cancel] at he

theorem mono {M' N' : VonNeumannAlgebra (GNS.space R)}
    (h : Fits M N) (hm : M' ≤ M) (hn : N ≤ N') : Fits M' N' := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.mono fun y hy => ((conjugate_mono _ hm).trans hy).trans hn⟩

theorem box (h : Fits M N) :
    ∃ a b c d : ℝ, 0 < d ∧ ∀ r s t : ℝ, |r-a| < d → |s-b| < d → |t-c| < d →
      conjugate (GNS.translationUnitary R (Axes.point r s t)) M ≤ N := by
  obtain ⟨_, hx⟩ := h
  exact Axes.box hx

theorem pair (y : Point 2) (h : conjugate (GNS.translationUnitary R y) M ≤ N)
    (ha : A ∈ M) :
    (GNS.translation R y (A (GNS.vacuum R)), GNS.translation R y (star A (GNS.vacuum R))) ∈
      Modular.vacuumPairs N (GNS.vacuum R) := by
  let V := GNS.translationUnitary R y
  refine ⟨V.conjStarAlgEquiv A, h ?_, ?_⟩
  · rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact ha
  · have hstar : V.conjStarAlgEquiv (star A) = star (V.conjStarAlgEquiv A) :=
      V.conjStarAlgEquiv.map_star' A
    rw [← hstar]
    change _ = (GNS.translation R y (A (GNS.translation R (-y) (GNS.vacuum R))),
      GNS.translation R y (star A (GNS.translation R (-y) (GNS.vacuum R))))
    rw [GNS.translation_vacuum]

theorem op (a b c h s : ℝ) :
    (translated (GNS.timeGroup R time) h A ((Axes.realFrame R).move a b c)
      (GNS.translation R (-Axes.point a b c))).op s =
      (GNS.translationUnitary R (Axes.point (a+h*s) (b+h*s) (c+h*s))).conjStarAlgEquiv A := by
  rw [Axes.move, ← Axes.point_add, Axes.point_diag]
  ext x
  change GNS.translation R _ (GNS.translation R _ (A (GNS.translation R _ (GNS.translation R _ x)))) =
    GNS.translation R _ (A (GNS.translation R _ x))
  rw [neg_add_rev, neg_smul, GNS.translation_add, GNS.translation_add]
  rfl

end Fits
end UniqueCFT.Diamond.Domain
end
