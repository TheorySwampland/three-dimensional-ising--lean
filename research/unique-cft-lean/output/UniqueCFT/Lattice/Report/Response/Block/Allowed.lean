module

public import UniqueCFT.Lattice.Report.FineSupport
public import UniqueCFT.Lattice.Report.Response.Block.Proof
import UniqueCFT.Lattice.Mixing.Parity

/-! A protocol's actual perturbed kernel has a centered, stationary
mark. The exponent and gain in its block estimate do not use the
new recipe, so a common gain can be used for all output letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter MeasureTheory Mixing QFTModel.Ising3D
open Response
open Entropy (Pattern readPattern)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s : ℕ}

namespace Allowed

variable (W : Allowed P s)

def referenceGain (n : ℕ) := Block.referenceGain ν p P.L s n W.copies P.menu.mark

theorem reading_eq : Block.reading W.copies P.menu.mark = Response.output W.table P.menu.mark := by
  funext σ
  simp [Block.reading, copies, Instrument.copies, Instrument.move, Instrument.onPattern,
    Response.output]

theorem reading_neg (σ : SpinConfiguration) :
    Block.reading W.copies P.menu.mark (fun i => !(σ i)) =
      -Block.reading W.copies P.menu.mark σ := by
  let e : Equiv.Perm P.menu.A := Function.Involutive.toPerm _ P.menu.involutive
  rw [Block.reading, Block.reading, Law.mean, Law.mean, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [Equiv.symm_apply_apply]
  change ((W.copies 0).kernel _).mass (P.menu.flip a) * P.menu.mark (P.menu.flip a) = _
  rw [W.copies_flip, P.menu.odd, mul_neg]

theorem reportAt : Block.ReportAt ν P.L s W.copies P.menu.mark P.menu.low := by
  have hS := (W.copies_sites 0).trans (Block.cell_subset s)
  refine ⟨W.pos, ?_, hS, fun b => (P.menu.unit b).le, ?_, ?_⟩
  · intro i σ
    rw [W.reading_eq]
    rfl
  · have he := (Block.reading_local hS P.menu.mark).integral_reversal ν
    simp only [W.reading_neg, integral_neg] at he
    exact eq_zero_of_neg_eq he
  · rw [W.reading_eq]
    have h := W.coefficient
    rw [Response.gain, one_div, inv_inv, Nat.floor_natCast] at h
    exact h.1

end Allowed

theorem Protocol.window_square (P : Protocol ν p) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ r : ℝ, r < 1/2 → ∀ f : RealTest, tsupport ⇑f ⊆ Metric.closedBall 0 r →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s,
        0 < W.referenceGain n ∧
        Block.squareError ν p s n W.copies P.menu.mark f (W.referenceGain n) ≤ C * (n:ℝ)^(-θ) := by
  obtain ⟨θ,hθ,h⟩ := Block.normalized_rate P.magnetic p P.menu.nonzero
  refine ⟨θ,hθ,?_⟩
  intro r hr f hf
  obtain ⟨C,hc,ht⟩ := h r hr f hf
  exact ⟨C,hc,ht.mono fun _ hv s W => hv s W.copies P.menu.mark W.reportAt⟩

end UniqueCFT.Report
end
