module

public import UniqueCFT.Lattice.Report.CellUpdate

/-! Finite cylinder and conditional probabilities of a true update.
Every term on the right is a sum over the finite fine alphabet. The
same formulas apply to each step in an iterated physical protocol. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open scoped Classical

namespace Update

variable {I O A B : Type} [Fintype A] [Fintype B] {π : I → O}
    {K : I → Instrument A} {G : O → Instrument B} {T : Update π A B}

/-- The new cell kernels agree with sampling the finite letter update.
All cells use the same old spin realization. -/
def Realizes (T : Update π A B) (K : I → Instrument A) (G : O → Instrument B) : Prop :=
  ∀ a k σ, (G k).kernel σ = (T.next K a k).kernel σ

variable (h : T.Realizes K G) (ν : ProbabilityMeasure SpinConfiguration)
    (a : A) {J : Finset I} {s : Finset O} {k : O} (y : O → B)

include h in
theorem Realizes.likelihood (σ : SpinConfiguration) (s : Finset O) :
    Instrument.likelihood G s y σ = Instrument.likelihood (T.next K a) s y σ :=
  Finset.prod_congr rfl fun j _ => congrArg (fun p : Law B => p.mass (y j)) (h a j σ)

variable [d : DecidableEq I]

include h in
theorem Realizes.probability (hs : T.inputs s ⊆ J) :
    (∫ σ, Instrument.likelihood G s y σ ∂ν.toMeasure) =
      ((Instrument.array (fun i : ↥J => K i.val)).law ν).mean ((T.compile J a).probability s y) := by
  have hd : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst d
  let _ : MeasurableSpace A := ⊤
  rw [BlockRule.mean_probability]
  apply integral_congr_ae
  exact ae_of_all _ fun σ => (h.likelihood a y σ s).trans
    (congrFun (T.likelihood_compile K a a hs y) σ)

include h in
theorem Realizes.conditioned (hs : T.inputs s ⊆ J) (hk : k ∉ s)
    (hc : T.active k ⊆ J) (b : B) :
    (Instrument.conditioned G ν s y (G k)).mass b =
      (((Instrument.array (fun i : ↥J => K i.val)).law ν).observed (T.compile J a).law s y).mean
        (fun x => ((T.compile J a).law k x).mass b) := by
  have hd : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst d
  let _ : MeasurableSpace A := ⊤
  rw [← T.next_conditioned K ν a a hs hk hc y b]
  simp only [Instrument.conditioned, h.likelihood a, h a]

end Update

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {i : P.menu.I} {t : ℝ} (W : Allowed P s)

def Follows (Y : Allowed P (s*n)) (hn : 0 < n) (t : ℝ) : Prop :=
  ((P.menu.rule Y.slot).update hn t P.menu.mark).Realizes W.copies Y.copies

theorem advance_follows (hn : 0 < n) (hi : P.applicable (s*n) i) (hf : (P.menu.rule i).Fits n)
    (he : W.error n i t ≤ P.menu.slack) :
    W.Follows (W.advance hi hf he) hn t :=
  W.advance_update hn hi hf he

end Allowed
end UniqueCFT.Report
end
