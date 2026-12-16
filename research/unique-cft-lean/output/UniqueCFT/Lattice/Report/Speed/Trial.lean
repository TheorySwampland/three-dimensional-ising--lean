module

public import UniqueCFT.Lattice.Report.Speed.Step
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring

/-! The finite analytic log partition formula computes exactly the
fixed-exterior trial. Normalizing the underlying fine law cancels
when only the output at the origin changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Real Speed
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a) (j : ℕ)
    (x : Site → P.menu.A) (u : Space P.menu.A)

def logPartition := log (partition (fun z => D.logWeight j x z u))

def trial := D.logPartition j (Function.update x 0 (x 0)) u -
  D.logPartition j (Function.update x 0 a) u

def posterior : Law (↥(input n j) → P.menu.A) := by
  have : Nonempty P.menu.A := ⟨a⟩
  exact gibbs (fun z => D.logWeight j x z u)

def instrument := D.rule.update D.positive (D.gain u) P.menu.mark

def prob := ((D.instrument u).compile (input n j) a).probability (box j) x

theorem prob_pos (z : ↥(input n j) → P.menu.A) : 0 < D.prob j x u z :=
  Finset.prod_pos fun _ _ => Law.positive _ _

theorem exp_logWeight (z : ↥(input n j) → P.menu.A) :
    exp (D.logWeight j x z u) = exp (score w (fun _ => a) z (fun _ => a) u) *
      D.prob j x u z := by
  rw [logWeight,exp_add,exp_sum]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [logLetter,exp_log (Law.positive _ _)]
  rfl

def prior (u : Space P.menu.A) :=
  finite w (fun _ => a) (fun _ : ↥(input n j) => a) u

theorem prob_mean :
    (prior (a := a) (w := w) (n := n) j u).mean (D.prob j x u) =
      partition (fun z => D.logWeight j x z u) /
        total w (fun _ => a) (fun _ : ↥(input n j) => a) u := by
  simp only [prior,Law.mean,finite,div_mul_eq_mul_div,← Finset.sum_div,partition,exp_logWeight]

theorem posterior_eq :
    D.posterior j x u =
      (prior (a := a) (w := w) (n := n) j u).observed
        ((D.instrument u).compile (input n j) a).law (box j) x := by
  ext z
  change exp (D.logWeight j x z u) / partition (fun y => D.logWeight j x y u) =
    (prior (a := a) (w := w) (n := n) j u).mass z * D.prob j x u z /
      (prior (a := a) (w := w) (n := n) j u).mean (D.prob j x u)
  rw [prob_mean,prior,finite,div_mul_eq_mul_div,
    div_div_div_cancel_right₀ (total_pos _ _ _ _).ne',exp_logWeight]

theorem logTrial_eq :
    D.rule.logTrial D.positive (D.gain u) P.menu.mark j a
      (prior (a := a) (w := w) (n := n) j u) x =
      D.logPartition j x u - log (total w (fun _ => a) (fun _ : ↥(input n j) => a) u) := by
  have : Nonempty P.menu.A := ⟨a⟩
  change log ((prior (a := a) (w := w) (n := n) j u).mean (D.prob j x u)) = _
  rw [prob_mean,log_div (partition_pos _).ne' (total_pos _ _ _ _).ne']
  rfl

theorem trial_eq :
    D.rule.trial D.positive (D.gain u) P.menu.mark j a
      (prior (a := a) (w := w) (n := n) j u) x a = D.trial j x u := by
  rw [Formula.trial,logTrial_eq,logTrial_eq,sub_sub_sub_cancel_right]
  rfl

theorem logPartition_analytic : AnalyticAt ℝ (D.logPartition j x) u := by
  have : Nonempty P.menu.A := ⟨a⟩
  let G := fun v => partition (fun z => D.logWeight j x z v)
  have h : AnalyticAt ℝ G u :=
    Finset.analyticAt_fun_sum _ fun z _ => (D.logWeight_analytic j x z u).rexp
  exact (analyticAt_log (show 0 < G u from partition_pos _)).fun_comp (f := G) h

theorem trial_analytic : AnalyticAt ℝ (D.trial j x) u :=
  (D.logPartition_analytic _ _ _).sub (D.logPartition_analytic _ _ _)

variable {D} {W : Allowed P s} {Y : Allowed P (s*n)} (h : D.Realized W Y)

include h in
theorem Realized.posterior_eq :
    D.posterior j x (W.radial w a) =
      (Instrument.region W.conditional (input n j) (fun _ => a) (fun _ => a)).observed
        (((P.menu.rule Y.slot).update D.positive (D.gain (W.radial w a)) P.menu.mark).compile
          (input n j) a).law (box j) x := by
  rw [Step.posterior_eq,prior,W.finite_radial,h.2]
  rfl

include h in
theorem Realized.trial_dist : dist (D.trial j x (W.radial w a)) (Y.q a x) ≤ P.price j := by
  have ht := h.1.trial_dist j a a x (fun _ => a) (fun _ => a)
  rw [h.2] at ht
  rw [← trial_eq,prior,W.finite_radial]
  exact ht

end UniqueCFT.Report.Radial.Step
end
