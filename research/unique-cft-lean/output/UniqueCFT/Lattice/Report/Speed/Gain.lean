module

public import UniqueCFT.Lattice.Report.Speed.Weight
public import UniqueCFT.Lattice.Report.Speed.Calibration
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith

/-! The actual finite calibration has a real analytic extension to
the whole radial Banach space. Its log is globally Lipschitz and
the physical range persists on the compact closure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real Radial
open scoped Classical

namespace Radial

variable {ν : CriticalState} {p : NormalizationTest} (P : Protocol ν p)
    (d n : ℕ) (w : Weight) (b : P.menu.A) (u : Space P.menu.A)

def second : ℝ :=
  (finite w (fun _ => b) (fun _ : ↥(buffer d n) => b) u).mean
    (squareReading p P.menu.mark d n)

def gain : ℝ := exp (-(log (second P d n w b u) * (1/2)))

theorem gain_pos : 0 < gain P d n w b u := exp_pos _

theorem analytic_second : AnalyticAt ℝ (second P d n w b) u := by
  exact Finset.analyticAt_fun_sum _ fun x _ =>
    (analytic_mass w (fun _ => b) x (fun _ : ↥(buffer d n) => b) u).mul
      (analyticAt_const (v := squareReading p P.menu.mark d n x))

end Radial

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s d n : ℕ}

namespace Allowed

variable (W : Allowed P s) (w : Weight) (a b : P.menu.A) (d n : ℕ)

theorem second_radial :
    Radial.second P d n w b (W.radial w a) =
      GainData.second p P.menu.mark (fun _ => b) (W.data d n b) := by
  rw [Radial.second,W.finite_radial]
  rfl

theorem gain_radial : Radial.gain P d n w b (W.radial w a) = W.automatic d n b := by
  rw [Radial.gain,W.second_radial]
  rfl

end Allowed

namespace Protocol.Certified

variable (C : P.Certified d n) (w : Weight) (b : P.menu.A) (u v : Space P.menu.A)

include C in
theorem radial_second_pos : 0 < Radial.second P d n w b u := by
  obtain ⟨s,i,hi⟩ := P.late.exists
  let W := Allowed.initial hi
  have hh : 0 < Radial.second P d n w b (W.radial w b) := by
    rw [W.second_radial]
    exact C.second _ W _
  let f := squareReading p P.menu.mark d n
  have hp : ∃ x, 0 < f x := by
    by_contra! hx
    exact hh.not_ge (Law.mean_le _ hx)
  obtain ⟨x,hx⟩ := hp
  let q := Radial.finite w (fun _ => b) (fun _ : ↥(Report.buffer d n) => b) u
  exact Finset.sum_pos' (f := fun x => q.mass x * f x)
    (fun z _ => mul_nonneg (q.positive z).le (sq_nonneg _))
    ⟨x,Finset.mem_univ x,mul_pos (q.positive x) hx⟩

include C in
theorem analytic_gain : AnalyticAt ℝ (Radial.gain P d n w b) u :=
  (((analyticAt_log (C.radial_second_pos w b u)).fun_comp
    (Radial.analytic_second P d n w b u)).mul (analyticAt_const (v := (1/2:ℝ)))).neg.rexp

include C in
theorem radial_log_gain_dist :
    dist (log (Radial.gain P d n w b u)) (log (Radial.gain P d n w b v)) ≤
      (Report.buffer d n).card * (2*w.cost*dist u v) := by
  have hl : dist (log (Radial.second P d n w b u)) (log (Radial.second P d n w b v)) ≤
      2 * ((Report.buffer d n).card * (2*w.cost*dist u v)) :=
    Speed.log_dist_mean
      (p := Radial.finite w (fun _ => b) (fun _ : ↥(Report.buffer d n) => b) u)
      (q := Radial.finite w (fun _ => b) (fun _ : ↥(Report.buffer d n) => b) v)
      (fun x => Radial.log_mass_dist w _ x _ u v)
      (f := squareReading p P.menu.mark d n) (fun _ => sq_nonneg _)
      (C.radial_second_pos w b u) (C.radial_second_pos w b v)
  rw [Real.dist_eq,abs_le] at hl
  rw [Radial.gain,Radial.gain,log_exp,log_exp,Real.dist_eq,abs_le]
  constructor <;> linarith only [hl.1,hl.2]

theorem radial_range (a : P.menu.A) (hu : u ∈ P.states w a) :
    Radial.gain P d n w b u ∈ Set.Icc C.low (C.high * n) := by
  have hc : Continuous (Radial.gain P d n w b) :=
    continuous_iff_continuousAt.mpr fun x => (C.analytic_gain w b x).continuousAt
  refine closure_minimal ?_ (isClosed_Icc.preimage hc) hu
  rintro _ ⟨m,W,rfl⟩
  rw [Set.mem_preimage,W.gain_radial]
  exact C.range m W b

theorem radial_gain_dist {a : P.menu.A} (hu : u ∈ P.states w a) (hv : v ∈ P.states w a) :
    dist (Radial.gain P d n w b u) (Radial.gain P d n w b v) ≤
      C.high * n * ((Report.buffer d n).card * (2*w.cost*dist u v)) :=
  Speed.dist_of_log (Radial.gain_pos _ _ _ _ _ _) (Radial.gain_pos _ _ _ _ _ _)
    (C.radial_range w b u a hu).2 (C.radial_range w b v a hv).2 (C.radial_log_gain_dist w b u v)

end Protocol.Certified
end UniqueCFT.Report
end
