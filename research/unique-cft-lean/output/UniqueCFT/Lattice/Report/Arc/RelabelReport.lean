module

public import UniqueCFT.Lattice.Report.Arc.RelabelPanel
public import UniqueCFT.Lattice.Report.Arc.Report
public import UniqueCFT.Lattice.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Spatial.Update
public import UniqueCFT.Lattice.Report.Null.RelabelSpan
public import UniqueCFT.Lattice.Report.Null.RelabelSpin

/-! The block transition is equivariant for every real gain. Thus
its Taylor evaluation on an arbitrary arc remains equivariant,
even when the gain is itself an observable of the state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    (B : Base A) (D : Step P n w a) (q : A ⊗[ℝ] Space P.menu.A) (ho : Odd n)

theorem report_spin :
    (report B D q).Equivariant (Relabel.spin P.menu.flip P.menu.involutive) ho := by
  intro z b
  change taylor B q (probability D (P.menu.flip ∘ z) (P.menu.flip b)) =
    taylor B q (probability D z b)
  exact congrArg (taylor B q) (funext fun u =>
    D.rule.block_flip n (D.gain u) P.menu.mark P.menu.odd z b)

omit [FiniteDimensional ℝ A] in
theorem spin_of_span (h : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
    (Submodule.span ℝ (P.states w a)).topologicalClosure) :
    (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q :=
  Relabel.symmetricRing_of_span (fun _ hv => P.spin_symmetric hv) h

theorem report_spatial {G : Type} [Group G] [Fintype G] {E : Spatial.Action G}
    (M : Spatial.MenuAction E P.menu) (g : G) :
    (report B D q).Equivariant (E.relabel M.act g) ho := by
  intro z b
  change taylor B q (probability D ((E.motion g).table (M.act g) ho z) (M.act g b)) =
    taylor B q (probability D z b)
  exact congrArg (taylor B q) (funext fun u =>
    (M.symmetric g).block ho D.slot (D.gain u) z b)

end UniqueCFT.Report.Arc
end
