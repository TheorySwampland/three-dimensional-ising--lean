module

public import UniqueCFT.Lattice.Report.Restart.Even
public import UniqueCFT.Lattice.Report.Speed.Trial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The even calibration test at a fixed exterior letter. Its finite
formula omits the central output from the record and averages that
letter's tag against the resulting posterior on the fine alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D Radial
open Radial.Step (input)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {f : RealTest}
    {n : ℕ} (M : Restart.EvenMarker P f) (w : Weight) (i : P.menu.I) (a : P.menu.A)
    (hn : 0 < n) (j : ℕ)

def trial (u : Space P.menu.A) (t : ℝ) : ℝ :=
  let q := finite w (fun _ => a) (fun _ : ↥(input n j) => a) u
  let T := ((P.menu.rule i).update hn t P.menu.mark).compile (input n j) a
  (q.observed T.law ((box j).erase 0) (fun _ => a)).mean
    (fun x => (T.law 0 x).mean (fun b => if M.tag b then 1 else 0))

set_option maxHeartbeats 500000 in
theorem trial_analytic (g : Space P.menu.A → ℝ) (hg : ∀ u, AnalyticAt ℝ g u)
    (u : Space P.menu.A) : AnalyticAt ℝ (fun v => trial M w i a hn j v (g v)) u := by
  let q := fun v => finite w (fun _ => a) (fun _ : ↥(input n j) => a) v
  let T := fun v => ((P.menu.rule i).update hn (g v) P.menu.mark).compile (input n j) a
  let O := (box j).erase 0
  let L := fun v => (T v).probability O (fun _ => a)
  let H := fun b => if M.tag b then (1:ℝ) else 0
  have hm (k : Site) (x : ↥(input n j) → P.menu.A) (b : P.menu.A) :
      AnalyticAt ℝ (fun v => ((T v).law k x).mass b) u := by
    let F := P.menu.rule i
    let z := Step.table (a := a) n j x k
    let r := fun l => Response.Block.U n (F.test l) P.menu.mark z
    have hv := (hg u).smul (analyticAt_const (v := r))
    exact ((F.regular b).2 _).fun_comp hv
  have hl (x) : AnalyticAt ℝ (fun v => L v x) u :=
    Finset.analyticAt_fun_prod O fun k _ => hm k x a
  have hq (x) : AnalyticAt ℝ (fun v => (q v).mass x) u :=
    analytic_mass w (fun _ => a) x (fun _ : ↥(input n j) => a) u
  have ha (x) : AnalyticAt ℝ (fun v => ((T v).law 0 x).mean H) u :=
    Finset.analyticAt_fun_sum _ fun b _ => (hm 0 x b).mul (analyticAt_const (v := H b))
  have hd : AnalyticAt ℝ (fun v => (q v).mean (L v)) u :=
    Finset.analyticAt_fun_sum _ fun x _ => (hq x).mul (hl x)
  have he : AnalyticAt ℝ (fun v => (q v).mean (fun x =>
      L v x * ((T v).law 0 x).mean H)) u :=
    Finset.analyticAt_fun_sum _ fun x _ => (hq x).mul ((hl x).mul (ha x))
  have hp : 0 < (q u).mean (L u) :=
    (q u).mean_pos fun _ => Finset.prod_pos fun _ _ => Law.positive _ _
  simp only [trial, Law.observed, Law.tilt_mean]
  exact he.div hd hp.ne'

end UniqueCFT.Report.Gauge
end
