module

public import StressTensor.IsingIII.Deformation.Variation.Flow
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! The local composition identity of a compact motion propagates
throughout its time interval. The initial velocity then determines the
derivative at every time in that interval. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {v : Fin 3 → RealTest} (B : Deformation.Variation.Motion v)

/-- For fixed first time, composing both sides on the right by a short
motion preserves and reflects their equality. The equality is thus
locally constant on the whole admissible interval of second times. -/
theorem motion_add (t s : ℝ) (hts : |t| + |s| < B.r) (x : Point 2) :
    B.φ (t + s) x = B.φ t (B.φ s x) := by
  let I := Set.Ioo (-(B.r - |t|)) (B.r - |t|)
  let P := fun u : I => ∀ y, B.φ (t + u.val) y = B.φ t (B.φ u.val y)
  have hc : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    have hu : |u.val| < B.r - |t| := abs_lt.mpr u.property
    have hu' : |u.val| < B.r := hu.trans_le (sub_le_self _ (abs_nonneg _))
    have htu : |t + u.val| < B.r := (abs_add_le _ _).trans_lt (by linarith only [hu])
    have hz : Tendsto (fun w : I => w.val - u.val) (𝓝 u) (𝓝 0) := by
      simpa only [sub_self] using (continuous_subtypeVal.tendsto u).sub_const u.val
    filter_upwards [hz.eventually (B.add _ htu), hz.eventually (B.add _ hu')] with w h₁ h₂
    simp only [add_assoc, add_sub_cancel] at h₁ h₂
    apply propext
    constructor
    · intro h y
      obtain ⟨z, rfl⟩ := (B.φ (w.val - u.val)).surjective y
      rw [← h₁, ← h₂, h z]
    · intro h y
      rw [h₁, h₂, h]
  have hs : s ∈ I := abs_lt.mp (by linarith only [hts] : |s| < B.r - |t|)
  have h₀ : (0 : ℝ) ∈ I := abs_lt.mp (by
    rw [abs_zero]
    linarith only [hts, abs_nonneg s] : |(0 : ℝ)| < B.r - |t|)
  let : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have he : P ⟨s, hs⟩ = P ⟨0, h₀⟩ :=
    hc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  have hp : P ⟨0, h₀⟩ := fun y => by simp only [add_zero, B.zero]
  exact (he.mpr hp) x

/-- A short increment acts on the current position by the initial
velocity, with the inverse sign appropriate to the transported test. -/
theorem motion_deriv (t : ℝ) (ht : |t| < B.r) (x : Point 2) :
    HasDerivAt (fun s => B.φ s x) (-Strain.velocity v (B.φ t x)) t := by
  have h : HasDerivAt (fun s => B.φ s (B.φ t x)) (-Strain.velocity v (B.φ t x)) (t - t) := by
    rw [sub_self]
    exact B.tangent _
  refine (h.comp_sub_const t t).congr_of_eventuallyEq ?_
  have hc : Continuous (fun s : ℝ => |s - t| + |t|) := by fun_prop
  have hlt : |t - t| + |t| < B.r := by simpa using ht
  filter_upwards [(hc.tendsto t).eventually_lt_const hlt] with s hs
  simpa only [sub_add_cancel] using motion_add B (s - t) t hs x

/-- One smooth compact motion with a common group interval and a
velocity equation at every time, uniformly for all initial positions. -/
theorem exists_motion (hv : IsCompactFamily v) :
    ∃ B : Deformation.Variation.Motion v,
      (∀ t s : ℝ, |t| + |s| < B.r → ∀ x, B.φ (t + s) x = B.φ t (B.φ s x)) ∧
      (∀ t : ℝ, |t| < B.r → ∀ x,
        HasDerivAt (fun s => B.φ s x) (-Strain.velocity v (B.φ t x)) t) := by
  obtain ⟨B⟩ := Deformation.Variation.exists_motion hv
  exact ⟨B, motion_add B, motion_deriv B⟩

end StressTensor.IsingIII.WardCharge.Observable.Flow
