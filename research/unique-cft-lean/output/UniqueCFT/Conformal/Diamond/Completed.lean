module

public import UniqueCFT.Conformal.Diamond.CompletedRegion
public import UniqueCFT.Conformal.Diamond.ConeFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Geometric inclusions of completed diamonds. A residual open
diamond supplies an entire set of translations for the direct
inclusion. A translated wedge does the same for the dual inclusion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Domain Set Filter
open UniqueCFT.Geometry.Wedge (conjugate)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) {T a ρ : ℝ}

theorem whole_half {e : Point 2} (he : e ∈ closedFutureCone 2) (t : ℝ) (ht : 0 ≤ t) :
    conjugate (GNS.translationUnitary R (t • e)) (whole hμ hR) ≤ whole hμ hR := by
  rw [whole, completed_translate]
  apply completed_mono
  rintro _ ⟨x,hx,rfl⟩
  exact add_closed hx (closed_smul he ht)

theorem completed_inclusion {U b : ℝ} (h₁ : U ≤ T) (h₂ : T+a ≤ U+b) :
    completed hμ hR T a ≤ completed hμ hR U b := by
  apply completed_mono
  intro x hx
  constructor
  · have h := add_closed hx.1 (time_scale_future (sub_nonneg.mpr h₁))
    rwa [show x - T • time + (T-U) • time = x - U • time by module] at h
  · have h := add_closed hx.2 (time_scale_future (sub_nonneg.mpr h₂))
    rwa [show (T+a) • time - x + (U+b-(T+a)) • time = (U+b) • time - x by module] at h

theorem completed_time (t T a : ℝ) :
    conjugate (GNS.translationUnitary R (t • time)) (completed hμ hR T a) =
      completed hμ hR (T+t) a := by
  rw [completed, completed_translate, completed]
  apply congrArg (completedRegion hμ hR)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    constructor
    · rw [show y + t • time - (T+t) • time = y - T • time by module]
      exact hy.1
    · rw [show (T+t+a) • time - (y+t • time) = (T+a) • time - y by module]
      exact hy.2
  · intro hx
    refine ⟨x - t • time, ⟨?_,?_⟩, sub_add_cancel _ _⟩
    · rw [show x - t • time - T • time = x - (T+t) • time by module]
      exact hx.1
    · rw [show (T+a) • time - (x-t • time) = (T+t+a) • time - x by module]
      exact hx.2

theorem completed_inside {y : Point 2} (hy : y ∈ region (T+ρ) (a-2*ρ)) :
    conjugate (GNS.translationUnitary R y) (completed hμ hR (-ρ) (2*ρ)) ≤
      completed hμ hR T a := by
  rw [completed,completed_translate]
  apply completed_mono
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · have h := add_closed hx.1 (show y - (T+ρ) • time ∈ closedFutureCone 2 from
      ⟨hy.1.1.le,hy.1.2.le⟩)
    rwa [show x - (-ρ) • time + (y - (T+ρ) • time) = x + y - T • time by module] at h
  · have h := add_closed hx.2 (show (T+ρ+(a-2*ρ)) • time - y ∈ closedFutureCone 2 from
      ⟨hy.2.1.le,hy.2.2.le⟩)
    rwa [show ((-ρ)+2*ρ) • time - x + ((T+ρ+(a-2*ρ)) • time - y) =
      (T+a) • time - (x+y) by module] at h

theorem completed_outside {y : Point 2} (hy : y ∈ beside (T-ρ) (a+2*ρ)) :
    conjugate (GNS.translationUnitary R y) (completed hμ hR (-ρ) (2*ρ)) ≤
      (completed hμ hR T a).commutant := by
  apply le_trans _ (completed_beside hμ hR T a)
  rw [completed,completed_translate]
  apply completed_mono
  rintro _ ⟨x,hx,rfl⟩
  have h₁ := first_lt hx.1
  have h₂ := first_lt hx.2
  simp [time] at h₁ h₂
  change -T < (x 1+y 1) - (x 0+y 0) ∧ T+a < (x 1+y 1) + (x 0+y 0)
  constructor <;> linarith only [hy.1,hy.2,(abs_lt.mp h₁).1,(abs_lt.mp h₂).1]

theorem completed_fits (T : ℝ) (ha : 2*ρ < a) :
    Fits (completed hμ hR (-ρ) (2*ρ)) (completed hμ hR T a) := by
  obtain ⟨u,hu⟩ := nonempty (T+ρ) (sub_pos.mpr ha)
  exact ⟨u, ((isOpen_region _ _).eventually_mem hu).mono fun _ => completed_inside hμ hR⟩

theorem completed_fits_dual (T a ρ : ℝ) :
    Fits (completed hμ hR (-ρ) (2*ρ)) (completed hμ hR T a).commutant := by
  obtain ⟨u,hu⟩ := beside_nonempty (T-ρ) (a+2*ρ)
  exact ⟨u, ((isOpen_beside _ _).eventually_mem hu).mono fun _ => completed_outside hμ hR⟩

end UniqueCFT.Diamond.Future
end
