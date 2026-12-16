module

public import UniqueCFT.Lattice.Report.Arc.RelabelPanel
public import UniqueCFT.Lattice.Report.Arc.PosteriorReverse
public import UniqueCFT.Lattice.Report.Null.Resampling.RelabelProjection

/-! Exact equivariance of the posterior through the infinite-volume
limit. The observed and exterior fine configurations transform
together, without any restriction on their exterior values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open Resampling (Word RegularEnergy)
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Base A} {n : ℕ} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {T : Reading B n Y} {r : Relabel Y} {ho : Odd n}
    (hc : RegularEnergy w a q) (hq : r.SymmetricRing w q)
    (ht : T.Equivariant r ho)

include hc hq ht

theorem weight_relabel (j : ℕ) (x e : Site → Y) (z : Word Y (size n j)) :
    weight w a q T j (r.table x) (r.table e) (r.word _ z) =
      weight w a q T j x e z := by
  rw [weight,weight,hq.mass_eq hc,likelihood_relabel a ht]

theorem mass_relabel (j : ℕ) (x e : Site → Y) (z : Word Y (size n j)) :
    mass w a q T j (r.table x) (r.table e) (r.word _ z) = mass w a q T j x e z := by
  have hp : partition w a q T j (r.table x) (r.table e) = partition w a q T j x e := by
    symm
    exact Fintype.sum_equiv (r.word _) _ _ (fun v => (weight_relabel hc hq ht j x e v).symm)
  rw [mass,mass,normFactor,normFactor,hp,weight_relabel hc hq ht]

theorem expect_relabel (j : ℕ) (x e : Site → Y) (f : A ⊗[ℝ] ↥(localized Y)) :
    expect w a q T j (r.table x) (r.table e) (fun y => eval y f) =
      expect w a q T j x e (fun y => eval y (r.reading.baseChange A f)) := by
  symm
  refine Fintype.sum_equiv (r.word _) _ _ fun z => ?_
  simp only [mass_relabel hc hq ht,Relabel.overwrite_table,Relabel.reading_eval]

variable [FiniteDimensional ℝ A]

theorem Solved.relabel (h : Solved w a q T) (f : A ⊗[ℝ] ↥(localized Y)) :
    r.reading.baseChange A (reverse w a q T f) =
      reverse w a q T (r.reading.baseChange A f) := by
  refine eval_ext fun x => ?_
  rw [Relabel.reading_eval]
  let b := Module.finBasis ℝ A
  apply b.ext_elem
  intro i
  let e : Site → Y := fun _ => a
  exact tendsto_nhds_unique
    ((h.limit f (r.table x) (r.table e) (b.coord i)).congr
      (fun j => congrArg (b.coord i) (expect_relabel hc hq ht j x e f)))
    (h.limit _ x e (b.coord i))

end UniqueCFT.Report.Arc.Posterior
end
