module

public import UniqueCFT.Analysis.Rigidity.Arc.Transport
public import UniqueCFT.Analysis.Rigidity.Arc.RealForm
public import UniqueCFT.Lattice.Report.Arc.CenterJacobian

/-! Construct the pairing over a finite center point. Its first slot
uses the full analytic lift. The residue reads the same center map in
both slots even when the finite coefficient algebra is nonreduced. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Report.Null Report.Arc
open _root_.UniqueCFT.Rigidity.Arc (centerForm transport transport_apply transport_symmetric RealJet)
open scoped TensorProduct RealInnerProductSpace

variable {E A V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {T : E → E} {x : E}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (M : Germ T x) (b : Report.Null.Base A) (z : A ⊗[ℝ] M.Base)

theorem transport_pairing (hz : coefficient b.residue.toLinearMap z = 0)
    (hT : AnalyticAt ℝ T x)
    (l : E →L[ℝ] V) (L : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] V)
    (U : Module.End A (A ⊗[ℝ] V))
    (H : A ⊗[ℝ] V →ₗ[A] A ⊗[ℝ] V →ₗ[A] A)
    (hl : ∀ v, coefficient b.residue.toLinearMap (L v) =
      l (coefficient b.residue.toLinearMap v))
    (ht : ∀ v, L (taylorMap b (M.arcPoint b z) T v) = U (L v))
    (hr : ∀ u v, b.residue (H u v) =
      ⟪coefficient b.residue.toLinearMap u,coefficient b.residue.toLinearMap v⟫)
    (hs : ∀ n ≤ b.order-1, ∀ ψ : A →ₐ[ℝ] RealJet n, ∀ u v,
      ψ (H u v) = ψ (H v u) ∧ ψ (H (U u) v) = ψ (H u (U v))) :
    ∃ P : A ⊗[ℝ] M.Base →ₗ[A] A ⊗[ℝ] M.Base →ₗ[A] A,
      (∀ u v : M.Base, b.residue (P (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] v)) =
        centerForm (l.comp M.Base.subtypeL) v u) ∧
      ∀ n ≤ b.order-1, ∀ ψ : A →ₐ[ℝ] RealJet n, ∀ u v,
        ψ (P u (taylorMap b z M.drift v)) = ψ (P v (taylorMap b z M.drift u)) := by
  let i := M.Base.subtype.baseChange A
  let J := M.arcJacobian b z
  refine ⟨transport L J i H,?_,?_⟩
  · intro u v
    rw [transport_apply,hr,hl,hl]
    simp only [i,J,M.arc_jacobian_residue b z hz hT,coefficient_baseChange,
      coefficient_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
    exact real_inner_comm _ _
  · intro n hn ψ u v
    exact transport_symmetric L J i H (M.arc_jacobian b z hz hT)
      ht ψ.toRingHom (hs n hn ψ) u v

end UniqueCFT.Rigidity.Germ
end
