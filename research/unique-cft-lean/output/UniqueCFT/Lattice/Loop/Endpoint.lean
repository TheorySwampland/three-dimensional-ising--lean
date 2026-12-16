module

public import UniqueCFT.Lattice.Loop.Experiment
public import UniqueCFT.Lattice.Loop.ForceWork
public import UniqueCFT.Selection.Loop.Work
public import UniqueCFT.Selection.Loop.Column

/-! The physical comparison criterion for the actual critical lattice.
The cost of all three discarded tails comes from the common work of
the two shoulders, using the original and transformed label laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D Selection Selection.Loop
open Filter Set MeasureTheory Real
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile}

theorem planeWorkCover (h : LoopData P (planeEntropy ν) (log 2)) :
    WorkCover P (planeEntropy ν) (fun i => pairWork ν (P.scale i)) := by
  intro i z hz
  have hb := mul_pos (P.admissible i).1 (show 0 < z.1 by linarith only [hz.1])
  have hp := (mul_le_of_le_one_right (P.admissible i).1.le
    (show z.1 ≤ 1 by linarith only [hz.2])).trans_lt
    ((P.admissible i).2.trans_lt h.balance.angle)
  have hx := mul_pos (exp_pos z.2.2) (exp_pos z.2.1.1)
  have hy := mul_pos (exp_pos z.2.2) (exp_pos z.2.1.2)
  exact ⟨le_add_of_nonneg_right (Shoulder.payment_nonneg h.entropy hx _ hb hp),
    le_add_of_nonneg_left (Shoulder.payment_nonneg h.entropy hy _ hb hp)⟩

namespace Selection.AngularProbe

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]

/-- Fixed-angle and local pressure estimates at one endpoint. This
criterion refers to the actual state, measure and radii throughout. -/
structure PlaneBudget (Q : AngularProbe P Ω) (h : LoopData P (planeEntropy ν) (log 2))
    (t : ℕ → ℝ) : Prop where
  pos : Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).pos)
  neg : Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).neg)
  exit : Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).exit)
  upper : PolynomialBudget P (Q.law t) (Q.upperPrice (planeEntropy ν) t)
  repair : ∃ K : ℝ, 1 ≤ K ∧ ∀ d ∈ ({K, 2*K} : Set ℝ), ∀ a : RepairAperture P,
    a.angle =ᶠ[atTop] (fun i => d * P.scale i) →
    PolynomialBudget P (Q.law t) (Q.repairPrice h a t)
  collar : Q.CollarBound h t

variable {Q : AngularProbe P Ω} {h : LoopData P (planeEntropy ν) (log 2)}
    {T : ℕ → ℕ} {A q c : ℝ} {Y : ℝ → X}

theorem plane_comparison (hl : Q.localRadii) (hs : Q.innerSupport)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hb : ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (x : X), StrictMono k →
      Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t →
      Tendsto (Y ∘ t) atTop (𝓝 x) → Q.PlaneBudget h t)
    (hd : ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x : X), StrictMono k →
      Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t →
      Q.Endpoint T (fun i => pairWork ν (P.scale i)) k u →
      Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 x) →
      ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (fun j => Q.fixed h (t j) b - Q.fixed h (u j) b)
        atTop (𝓝 0)) :
    Q.Comparison Y T (fun i => pairWork ν (P.scale i)) := by
  apply comparison_of_fixed hl _ hd
  intro k t x hk ht hx
  have he := hb k t x hk ht hx
  obtain ⟨_, hK, hr⟩ := he.repair
  exact ⟨ht.local_limit hw hl hs (planeWorkCover h) (planeExteriorDecay ν) he.pos he.neg he.exit
    he.upper hK hr, he.collar⟩

end Selection.AngularProbe
end UniqueCFT
end
