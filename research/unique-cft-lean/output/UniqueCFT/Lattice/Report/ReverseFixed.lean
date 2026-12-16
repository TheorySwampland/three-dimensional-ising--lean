module

public import UniqueCFT.Lattice.Report.ReverseBuffer

/-! Additional fixed fine letters multiply the microscopic likelihood
from outside the reported block region. Local posterior expectations
at a fixed spin realization are unchanged by this additional factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Filter
open Instrument (blockLaw region likelihood likelihood_integral_pos conditioned_mean)
open scoped Classical Topology

namespace Update.Realizes

variable {A B : Type} [Fintype A] [Fintype B]
    {c : Site → Site} {T : Update c A B}
    {K : Site → Instrument A} {G : Site → Instrument B}
    {J D S O : Finset Site} {f : (Site → A) → ℝ}

set_option maxHeartbeats 500000 in
theorem fixed_reverse (h : T.Realizes K G) (ν : CriticalState) (a : A)
    (hd : D ⊆ O) (ho : T.inputs O ⊆ J) (hc : ∀ i ∈ S, c i ∈ D)
    (hf : Reads S f) (x : Site → B) (E : Finset Site) (y : Site → A) :
    ((blockLaw K ν.val J E y).observed (T.compile J a).law O x).mean
      (fun z => f (fill J a z)) =
      weightedMean ν (fun σ => Instrument.likelihood K E y σ * Instrument.likelihood G O x σ)
        (T.posteriorAt K a J D x f) := by
  unfold Law.observed weightedMean
  rw [Law.tilt_mean, blockLaw, conditioned_mean, conditioned_mean,
    div_div_div_cancel_right₀ (likelihood_integral_pos K ν.val E y).ne']
  apply congrArg₂ (· / ·)
  · apply integral_congr_ae
    refine .of_forall fun σ => ?_
    dsimp only
    rw [mul_assoc]
    apply congrArg (Instrument.likelihood K E y σ * ·)
    exact ((T.compile J a).mean_reverse (fun i => (K i.val).kernel σ) x hd
      (compile_reads a J hc hf)).trans
        (congrArg (· * T.posteriorAt K a J D x f σ) (h.probability_at a ho x σ))
  · apply integral_congr_ae
    exact .of_forall fun σ =>
      congrArg (Instrument.likelihood K E y σ * ·) (h.probability_at a ho x σ)

end Update.Realizes

namespace Instrument.KernelLimit

variable {A : Type} [Fintype A] {J O : Finset Site} {K : Site → Instrument A}
    {ν : ProbabilityMeasure SpinConfiguration} {Q : Site → (Site → A) → Law A}

theorem observed (h : KernelLimit K ν Q) (E : Outside J) (y : Site → A) (u : ↥J → A)
    (R : Site → (↥J → A) → Law A) (O : Finset Site) (x : Site → A)
    (f : (↥J → A) → ℝ) :
    Tendsto (fun i => ((blockLaw K ν J (E.cells i) y).observed R O x).mean f)
      atTop (𝓝 (((region Q J y u).observed R O x).mean f)) := by
  let L := fun z => ∏ j ∈ O, (R j z).mass (x j)
  have hL : ∀ z, 0 < L z := fun z => Finset.prod_pos fun j _ => (R j z).positive _
  simp only [Law.observed, Law.tilt_mean]
  exact (h.block_mean E y u (fun z => L z * f z)).div (h.block_mean E y u L)
    ((region Q J y u).mean_pos hL).ne'

end Instrument.KernelLimit
end UniqueCFT.Report
end
