module

public import UniqueCFT.Lattice.Transfer.DiskLimit
public import UniqueCFT.Lattice.Strip.Window.Single.Recovery
import Mathlib.Tactic.Positivity

/-!
# The Euclidean representative of a local time-zero insertion

Apply a local operator to the genuine time-zero vacuum. One field reading
in the ball of radius 6h represents its pairing with every reading in the
upper exterior of radius 7h. All constants are independent of the scale,
the observation volume, and the choice of a subsequential magnetic law.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Metric Entropy Mixing StripWindow
open Coupling (localField law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {S V : ℕ → Finset PlaneSite} {x : Single.Plane μ →L[ℝ] Single.Plane μ}

theorem samples_vacuum (r : Realization ν p a μ) (hs : ∀ n, S n ⊆ V n)
    (hV : Germ.Exhausts a V)
    {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    (h : Single.Approximates r hs hV X x) :
    Samples r (fun n => spinAction (planeLaw ν) (V n \ S n) (X n))
      (x (Single.one μ)).val :=
  ⟨fun n => Reads.measurable (spinAction_local _ _ (X n)),
    fun n => Single.observe r n (V n) (Single.act ν (hs n) (X n) (fun _ => 1)),
    Single.vacuum_limit r hs hV h, Single.observe_vacuum r hs X⟩

theorem exists_single_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        (r : Realization ν p a μ) (z : ℂ) {h : ℝ}, 0 < h →
      ∀ x : Single.Plane μ →L[ℝ] Single.Plane μ, Single.FiniteClosure r (ball z h) x →
      ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure, ‖w‖ ≤ C * (‖x‖ + 1) ∧
        ∀ b ∈ lpMeas ℝ ℝ (localField (farAbove z h)) 2 μ.toMeasure,
          ⟪w,b⟫ = ⟪(x (Single.one μ)).val,b⟫ := by
  obtain ⟨C, hc, h⟩ := Disk.exists_approx_proxy ν
  refine ⟨C, hc, ?_⟩
  intro p a μ r z t ht x hx
  let W := Likelihood.regionSites r.limit.1 (isBounded_closedBall (x := z) (r := t))
  have hw (n : ℕ) (i : PlaneSite) : i ∈ W n ↔ Likelihood.planarPoint (a n) i ∈ closedBall z t :=
    Likelihood.mem_regionSites r.limit.1 _ _ _
  have hwin : Single.Contains r W (ball z t) := by
    intro u hu
    refine .of_forall fun n i hi => (hw n i).mpr (ball_subset_closedBall ?_)
    exact hu (subset_closure ((u.mem_windowSites r.limit.1 n i).mp hi))
  obtain ⟨V, hs, hV⟩ := Germ.exists_exhaustion r.limit.1 W
  obtain ⟨X, hb, hX⟩ := Single.strong_closure r hs hV hwin hx
  have hp := h r.limit.1 z ht hs hV (fun n i hi => (hw n i).mp hi) (by positivity) X hb
  have hC := zero_lt_one.trans_le hc
  exact hp.representative (Disk.zone r.limit.1 z ht) (samples_vacuum r hs hV hX)
    (by positivity)

end UniqueCFT.Transfer
end
