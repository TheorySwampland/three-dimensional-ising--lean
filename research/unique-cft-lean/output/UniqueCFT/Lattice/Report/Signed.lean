module

public import UniqueCFT.Lattice.Report.Marginal
public import UniqueCFT.Lattice.Transfer.Screen
import Mathlib.Tactic.Ring

/-! Signed replacement of bounded separated tests controls the joint
marginal error, provided the far end is separated by one more surface.
The sign test is allowed to depend on the entire far pattern. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern cylinder readPattern measurableSet_cylinder)
open scoped Classical

variable {U : Type*} [Fintype U] (ν : CriticalState) (P : Instrument U)
  {s t A H : Finset Site}

/-- Posterior expectation followed by a fresh report on the same input. -/
def resample (s : Finset Site) (σ : SpinConfiguration) (f : Pattern s → ℝ) : ℝ :=
  (P.kernel σ).mean (fun u => ((microscopic ν s).posterior (P.given ν s) u).mean f)

theorem resample_local (f : Pattern s → ℝ) :
    Mixing.SpinLocal P.sites (fun σ => P.resample ν s σ f) := P.mean_local _

theorem integral_resample (f : Pattern t → Pattern s → ℝ) :
    (∫ σ, P.resample ν s σ (f (readPattern t σ)) ∂ν.val.toMeasure) =
      ∑ x, ∑ y, bridge ((microscopic ν s).posterior (P.given ν s))
        (P.jointPattern ν) x y * f y x := by
  have hl : Mixing.SpinLocal (P.sites ∪ t)
      (fun σ => P.resample ν s σ (f (readPattern t σ))) := by
    intro σ τ h
    dsimp only
    rw [Transfer.reads_pattern t σ τ (fun i hi => h i (Finset.mem_union_right _ hi))]
    exact P.resample_local ν _ σ τ (fun i hi => h i (Finset.mem_union_left _ hi))
  rw [← sum_pattern_integrals ν t (hl.integrable ν.val), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  let r := (microscopic ν s).posterior (P.given ν s)
  rw [setIntegral_congr_fun (measurableSet_cylinder y)
    (g := fun σ => P.resample ν s σ (f y))
    (fun σ hσ => congrArg (fun z => P.resample ν s σ (f z)) hσ)]
  change (∫ σ in cylinder y, ∑ u, (P.kernel σ).mass u * (r u).mean (f y) ∂ν.val.toMeasure) = _
  rw [integral_finsetSum _ (fun u _ =>
    (((P.locality u).integrable ν.val).mul_const ((r u).mean (f y))).integrableOn)]
  simp_rw [integral_mul_const]
  simp only [Law.mean, bridge, jointPattern, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold r; ring

theorem marginalError_sign (s t : Finset Site) :
    ∃ f : Pattern t → Pattern s → ℝ, (∀ y x, |f y x| ≤ 1) ∧
      marginalError ν P s t = ∫ σ, f (readPattern t σ) (readPattern s σ) -
        P.resample ν s σ (f (readPattern t σ)) ∂ν.val.toMeasure := by
  let D := fun x y => Entropy.Transfer.pair ν.val s t x y -
    bridge ((microscopic ν s).posterior (P.given ν s)) (P.jointPattern ν) x y
  let f := fun y x => if 0 ≤ D x y then (1 : ℝ) else -1
  refine ⟨f, fun y x => by unfold f; split <;> simp, ?_⟩
  have h₁ : Mixing.SpinLocal (s ∪ t) (fun σ => f (readPattern t σ) (readPattern s σ)) := by
    intro σ τ h
    dsimp only
    rw [Transfer.reads_pattern t σ τ (fun i hi => h i (Finset.mem_union_right _ hi)),
      Transfer.reads_pattern s σ τ (fun i hi => h i (Finset.mem_union_left _ hi))]
  have h₂ : Mixing.SpinLocal (P.sites ∪ t)
      (fun σ => P.resample ν s σ (f (readPattern t σ))) := by
    intro σ τ h
    dsimp only
    rw [Transfer.reads_pattern t σ τ (fun i hi => h i (Finset.mem_union_right _ hi))]
    exact P.resample_local ν _ σ τ (fun i hi => h i (Finset.mem_union_left _ hi))
  rw [integral_sub (h₁.integrable ν.val) (h₂.integrable ν.val), integral_resample,
    Mixing.pattern_pair_integral ν.val s t f, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sub_mul]
  change |D x y| = D x y * f y x
  unfold f
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]

/-- Signed errors are tested before taking an absolute value. -/
def Signed (s H : Finset Site) (ε : ℝ) : Prop :=
  ∀ (f : Pattern s → ℝ) (g : Pattern H → ℝ), (∀ x, |f x| ≤ 1) → (∀ h, |g h| ≤ 1) →
    |∫ σ, (f (readPattern s σ) - P.resample ν s σ f) * g (readPattern H σ)
      ∂ν.val.toMeasure| ≤ ε

theorem marginalError_of_signed {ε C : ℝ} (h : P.Signed ν s H ε) (hs : s ⊆ A)
    (hp : P.sites ⊆ A) (hcut : Entropy.Transfer.Separates ν.val A H t) (hc : 0 < C)
    (ho : Mixing.CrossRatioBound (Entropy.Transfer.pair ν.val H t) C) :
    P.marginalError ν s t ≤ C * ε := by
  obtain ⟨f, hf, he⟩ := P.marginalError_sign ν s t
  rw [he]
  apply (le_abs_self _).trans
  refine Transfer.joint_replacement hcut hc ho
    (fun τ σ => f (readPattern t τ) (readPattern s σ) -
      P.resample ν s σ (f (readPattern t τ))) ?_ ?_ ?_
  · intro τ σ σ' heq
    dsimp only
    rw [(Transfer.reads_pattern s).mono hs σ σ' heq]
    exact congrArg (_ - ·) ((P.resample_local ν (f (readPattern t τ))).mono hp σ σ' heq)
  · intro σ τ τ' heq
    dsimp only
    rw [Transfer.reads_pattern t τ τ' heq]
  · exact fun τ g hg => h _ _ (hf (readPattern t τ)) hg

end UniqueCFT.Report.Instrument
end
