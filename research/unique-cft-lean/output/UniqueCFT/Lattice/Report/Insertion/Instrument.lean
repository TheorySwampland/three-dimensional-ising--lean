module

public import UniqueCFT.Lattice.Report.Insertion.Operator

/-! Exact intertwining with the physical instrument derivative,
both for the calibrated update and with the gain held fixed.
The correction on every ambient direction is itself a single
admissible instrument direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block Filter
open QFTModel.Ising3D.QuantumFieldTheory
open Projection (instrument signed bracket)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {μ : FieldLaw} {K : Kernel P.menu.A} {Δ : ℝ}
    {D : Radial.Step P n w a} {u : Radial.Space P.menu.A}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    (hm : Mixed s W μ K) (hy : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hK : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X)
    (hs : IsScaleCovariant μ Δ) (hi : Interior P D.slot n) (ht : D.Transfer u)

def calibratedDirection (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (h : Fixed P D.slot μ n D.positive Δ K) (hi : Interior P D.slot n)
    (L : Direction P D.slot) : Direction P D.slot :=
  responseDirection h hi L (D.gain u) (fderiv ℝ D.gain u (instrument h w a L))

include hm hy hu hK hs ht

theorem Mixed.fixed_instrument (L : Direction P D.slot) :
    D.fixedPart u (instrument h w a L) =
      instrument h w a (responseDirection h hi L (D.gain u) 0) := by
  obtain ⟨_,hf⟩ := Projection.response_decay h (signed L)
  refine (ht.fine hf).2.trans (congrArg (bracket w a) ?_)
  funext x
  rw [Finset.sum_apply]
  exact hm.transfer_fine hy hu h hK hs hi L x

theorem Mixed.correction_instrument (v : Radial.Space P.menu.A) :
    D.correction u v =
      instrument h w a (responseDirection h hi 0 (D.gain u) (fderiv ℝ D.gain u v)) :=
  (ht.change v).trans (congrArg (bracket w a) (hm.transfer_gain hy hu h hK hs hi v))

theorem Mixed.derivative_instrument (L : Direction P D.slot) :
    D.derivativeLimit u (instrument h w a L) =
      instrument h w a (calibratedDirection D u h hi L) := by
  obtain ⟨_,hf⟩ := Projection.response_decay h (signed L)
  let v := instrument h w a L
  let β := fderiv ℝ D.gain u v
  refine (ht.full hf).trans (congrArg (bracket w a) ?_)
  funext x
  rw [Pi.add_apply,Finset.sum_apply]
  have hg : gainTest D u x β = D.response x u v 0 := funext (gainScore_eq D u x v)
  have ht' := hm.transfer_response hy hu h hK hs hi L β x
  rw [hg] at ht'
  exact ht'

end UniqueCFT.Report.Lift
end
