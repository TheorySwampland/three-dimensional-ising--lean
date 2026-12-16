module

public import UniqueCFT.Analysis.Rigidity.Arc.Analytic
public import UniqueCFT.Analysis.Rigidity.Approx.Preserve
public import UniqueCFT.Lattice.Report.Arc.EntryTransport
public import UniqueCFT.Lattice.Report.Arc.EntryPairing

/-! Choose the marker on the whole residual quotient before a finite
jet is selected. The same matrix in this quotient is then used for
every jet of the prescribed order or lower. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Report.Null Module
open _root_.UniqueCFT.Report.Arc (taylorMap taylorValue)
open _root_.UniqueCFT.Rigidity.Arc
open scoped TensorProduct RealInnerProductSpace

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : E → E} {x : E}

def MarkedAt {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Report.Null.Base A) (q : A ⊗[ℝ] E) (T : E → E) (l : E →L[ℝ] V) : Prop :=
  ∃ (L : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] V) (U : Module.End A (A ⊗[ℝ] V))
      (H : A ⊗[ℝ] V →ₗ[A] A ⊗[ℝ] V →ₗ[A] A),
    (∀ v, coefficient b.residue.toLinearMap (L v) =
      l (coefficient b.residue.toLinearMap v)) ∧
    (∀ v, L (taylorMap b q T v) = U (L v)) ∧
    (∀ u v, b.residue (H u v) =
      ⟪coefficient b.residue.toLinearMap u,coefficient b.residue.toLinearMap v⟫) ∧
    ∀ n ≤ b.order-1, ∀ ψ : A →ₐ[ℝ] RealJet n, ∀ u v,
      ψ (H u v) = ψ (H v u) ∧ ψ (H (U u) v) = ψ (H u (U v))

variable (M : Germ T x) {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : Basis ι ℝ M.Base) (l : E →L[ℝ] V)

theorem Germ.quotient_of_arc_marked (hT : AnalyticAt ℝ T x)
    (hm : ∀ (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] (b : Report.Null.Base A)
      (z : A ⊗[ℝ] M.Base), coefficient b.residue.toLinearMap z = 0 →
      taylorValue b z M.drift = 0 → MarkedAt b (M.arcPoint b z) T l) :
    QuotientTest d M.drift (centerForm (l.comp M.Base.subtypeL)) M.drift_zero := by
  apply QuotientTest.of_pairings d M.drift M.drift_zero (M.analytic_drift hT)
  intro N
  let b := entryBase d M.drift N M.drift_zero
  let z := entryPoint d M.drift N
  have hz : coefficient b.residue.toLinearMap z = 0 :=
    entry_residue d M.drift N M.drift_zero
  have hs : taylorValue b z M.drift = 0 :=
    entry_solve d M.drift N M.drift_zero (M.analytic_drift hT)
  obtain ⟨L,U,H,hl,ht,hr,hH⟩ := hm _ b z hz hs
  obtain ⟨P,hp,hc⟩ := M.transport_pairing b z hz hT l L U H hl ht hr hH
  refine ⟨P,fun i j => hp (d i) (d j),?_⟩
  intro n hn ψ i j
  exact hc n hn ψ (1 ⊗ₜ[ℝ] d i) (1 ⊗ₜ[ℝ] d j)

include d in
theorem Germ.relative_of_arc_marked (ha : Approx.Approximation ι) (hT : AnalyticAt ℝ T x)
    (hi : Function.Injective (l.comp M.Base.subtypeL))
    (hm : ∀ (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] (b : Report.Null.Base A)
      (z : A ⊗[ℝ] M.Base), coefficient b.residue.toLinearMap z = 0 →
      taylorValue b z M.drift = 0 → MarkedAt b (M.arcPoint b z) T l) :
    ∃ G, G 0 = centerForm (l.comp M.Base.subtypeL) ∧ Relative G M.drift := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  exact relative_of_jets d ha.preserves (M.analytic_drift hT) M.drift_zero
    M.drift_derivative.hasFDerivAt (centerForm_positive _ hi)
    (PairingTest.of_quotient d M.drift_zero (M.quotient_of_arc_marked d l hT hm))

include d in
theorem Germ.relative_of_marked (ha : Approx.Approximation ι) (hT : AnalyticAt ℝ T x)
    (hi : Function.Injective (l.comp M.Base.subtypeL))
    (hm : ∀ (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] (b : Report.Null.Base A)
      (q : A ⊗[ℝ] E), coefficient b.residue.toLinearMap q = x →
      taylorValue b q T = q → MarkedAt b q T l) :
    ∃ G, G 0 = centerForm (l.comp M.Base.subtypeL) ∧ Relative G M.drift :=
  M.relative_of_arc_marked d l ha hT hi fun A _ _ _ b z hz hs =>
    hm A b (M.arcPoint b z) (M.arc_residue b z hz) (M.arc_fixed b z hz hT hs)

end UniqueCFT.Rigidity
end
