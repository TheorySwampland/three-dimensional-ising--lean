module

public import UniqueCFT.Lattice.Report.HiddenBoundary
import Mathlib.Tactic.Ring

/-! Exact finite-volume factorization across a complete pin layer.
This identifies the conditional single-cell reference marginal using
only the free interior cells and the adjacent spin boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D MeasureTheory Mixing Seam
open Entropy (Pattern readPattern cylinder)
open Collar (pin)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V)
    {U S J : Finset Site} {i : Site} {u v : H.Mask} {b c : Site → P.menu.A}

theorem evidence_congr (h : H.Common U b c u v) :
    H.evidence U b u = H.evidence U c v := by
  funext σ
  exact Finset.prod_congr rfl fun j hj =>
    congrArg₂ (fun b u => H.weight j b u σ) (h j hj).1 (h j hj).2

theorem separate_mass (h : Wall U S) (hj : U ∪ S ⊆ J) (b : Site → P.menu.A) (u : H.Mask)
    {w : Pattern (S.biUnion (cell D))} {c : ℝ}
    (hpin : H.evidence S b u = fun σ => c * pin w σ) :
    H.mass J b u =
      (∫ σ in cylinder w, H.evidence (J \ (U ∪ S)) b u σ * c ∂ν.val.toMeasure) *
        recordPrediction ν.val (U.biUnion (cell D)) (S.biUnion (cell D)) (H.evidence U b u)
          (extendSpin _ w) := by
  let O := J \ (U ∪ S)
  let X := fun σ => H.evidence O b u σ * c
  have lx : SpinLocal (O.biUnion (cell D)) X :=
    fun σ τ e => congrArg (· * c) (H.evidence_local O b u σ τ e)
  have hs := (h.boundary V.pos).separates ν (A := U.biUnion (cell D)) (fun _ hx => hx)
    (B := O.biUnion (cell D)) (by
      intro x hx he
      obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp he
      obtain rfl := cell_unique hx hy
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hj))
  have he : H.evidence J b u = fun σ => H.evidence U b u σ * (X σ * pin w σ) := by
    rw [← H.located hj b u]
    have hp : H.evidence (U ∪ S) b u = fun σ => H.evidence U b u σ * H.evidence S b u σ :=
      funext fun _ => Finset.prod_union h.apart
    rw [hp, hpin]
    funext σ
    change H.evidence O b u σ * (H.evidence U b u σ * (c * pin w σ)) =
      H.evidence U b u σ * ((H.evidence O b u σ * c) * pin w σ)
    ring
  unfold mass
  rw [he, Collar.cut_predict ν hs (H.evidence_local U b u) lx (Collar.pin_local w),
    ← pin_mul_local ν w X (recordPrediction_local ν.val (U.biUnion (cell D))
      (S.biUnion (cell D)) (H.evidence U b u)), ← Collar.pin_integral ν w]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

end UniqueCFT.Report.Hidden
end
