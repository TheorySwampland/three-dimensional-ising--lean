module

public import UniqueCFT.Analysis.FirstOrder
public import UniqueCFT.Lattice.Report.Speed.Gain
public import UniqueCFT.Lattice.Report.Speed.Local
public import UniqueCFT.Lattice.Report.Speed.Partition
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! An analytic gain and a fixed slot specify one trial at every
radius. The same first-order constants control the log probability of
every coarse letter, irrespective of the surrounding configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Real
open scoped Classical ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n s d : ℕ}
    {w : Weight} {a : P.menu.A}

set_option synthInstance.maxHeartbeats 100000 in
theorem Protocol.region_convex (P : Protocol ν p) (w : Weight) : Convex ℝ (P.region w) := by
  intro x hx y hy u v hu hv huv j
  change ‖u • x j + v • y j‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx j) hu)
    (mul_le_mul_of_nonneg_left (hy j) hv)).trans_eq
      (by rw [← add_mul,huv,one_mul])

namespace Radial

structure Step (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A) where
  positive : 0 < n
  slot : P.menu.I
  gain : Space P.menu.A → ℝ
  analytic : ∀ u, AnalyticAt ℝ gain u

namespace Step

variable (D : Step P n w a)

def calibrated (C : P.Certified d n) (w : Weight) (a b : P.menu.A) (i : P.menu.I) :
    Step P n w a :=
  ⟨C.ready.width,i,Radial.gain P d n w b,C.analytic_gain w b⟩

def Realized (W : Allowed P s) (Y : Allowed P (s*n)) : Prop :=
  W.Follows Y D.positive (D.gain (W.radial w a)) ∧ Y.slot = D.slot

theorem calibrated_actual (C : P.Certified d n) (w : Weight) (a b : P.menu.A)
    {W : Allowed P s} {Y : Allowed P (s*n)} {hn : 0 < n} {i : P.menu.I}
    (h : W.Follows Y hn (W.automatic d n b)) (hi : Y.slot = i) :
    (calibrated C w a b i).Realized W Y := by
  refine ⟨?_,hi⟩
  simp only [calibrated,W.gain_radial]
  exact h

abbrev rule := P.menu.rule D.slot

def logLetter (z : Response.Block.Table n P.menu.A) (b : P.menu.A) (u : Space P.menu.A) :=
  log ((D.rule.block n (D.gain u) P.menu.mark z).mass b)

theorem logLetter_analytic (z : Response.Block.Table n P.menu.A) (b : P.menu.A)
    (u : Space P.menu.A) : AnalyticAt ℝ (D.logLetter z b) u := by
  let F := D.rule
  let v := fun j => Response.Block.U n (F.test j) P.menu.mark z
  have hv := (D.analytic u).smul (analyticAt_const (v := v))
  have hl := ((F.regular b).2 _).fun_comp hv
  have h : AnalyticAt ℝ (fun v => (F.block n (D.gain v) P.menu.mark z).mass b) u := hl
  have hg := (analyticAt_log ((F.block n (D.gain u) P.menu.mark z).positive b)).fun_comp
    (f := fun v => (F.block n (D.gain v) P.menu.mark z).mass b) h
  exact hg

theorem logLetter_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z b, FirstOrder (D.logLetter z b) (P.region w) C := by
  obtain ⟨C,hC,h⟩ := FirstOrder.finite
    (fun i : Response.Block.Table n P.menu.A × P.menu.A => D.logLetter i.1 i.2)
    (fun i => D.logLetter_analytic _ _) (P.region_compact w) (P.region_convex w)
  exact ⟨C,hC,fun z b => h (z,b)⟩

abbrev input (n j : ℕ) := box (n*(j+2))

def table (n j : ℕ) (z : ↥(input n j) → P.menu.A) (k : Site) :
    Response.Block.Table n P.menu.A :=
  fun i => Update.fill (input n j) a z (Formula.offset n k i).val

def logWeight (j : ℕ) (x : Site → P.menu.A) (z : ↥(input n j) → P.menu.A)
    (u : Space P.menu.A) :=
  score w (fun _ => a) z (fun _ => a) u +
    ∑ k ∈ box j, D.logLetter (table (a := a) n j z k) (x k) u

theorem logWeight_analytic (j : ℕ) (x : Site → P.menu.A) (z : ↥(input n j) → P.menu.A)
    (u : Space P.menu.A) : AnalyticAt ℝ (D.logWeight j x z) u :=
  ((score w (fun _ => a) z (fun _ => a)).analyticAt u).add
    (Finset.analyticAt_fun_sum _ fun k _ => D.logLetter_analytic (table (a := a) n j z k) (x k) u)

end Step
end Radial
end UniqueCFT.Report
end
