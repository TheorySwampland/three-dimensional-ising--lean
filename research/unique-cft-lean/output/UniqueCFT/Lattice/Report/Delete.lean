module

public import UniqueCFT.Lattice.Report.Local
import Mathlib.Tactic.Linarith

/-! Delete the dependence of a likelihood on a protected region by
taking its minimum over all completions. The remaining weight is a
strictly positive exterior observation. This argument uses no bound
on the number or probability of the exterior records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Real

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {J : Finset I} {f L : (I → A) → ℝ} {ε d : ℝ}

/-- Log-likelihood oscillation on varying only the entries in J. -/
def LogOscillation (J : Finset I) (L : (I → A) → ℝ) (ε : ℝ) : Prop :=
  ∀ x y, (∀ i ∈ Jᶜ, x i = y i) → log (L x) - log (L y) ≤ ε

/-- An exterior lower envelope attains the desired single exponential
factor. Choosing an arbitrary external reference twice can lose a factor
of two in the exponent. -/
theorem LogOscillation.exterior (h : LogOscillation J L ε) (hL : ∀ x, 0 < L x) :
    ∃ G : (I → A) → ℝ, Reads Jᶜ G ∧ (∀ x, 0 < G x) ∧
      (∀ x, G x ≤ L x) ∧ (∀ x, L x ≤ exp ε * G x) := by
  have hmin (x : I → A) : ∃ y : I → A, ∀ z : I → A, L (splice J y x) ≤ L (splice J z x) := by
    obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ
      (fun z => L (splice J z x)) ⟨x, Finset.mem_univ x⟩
    exact ⟨y, fun z => hy z (Finset.mem_univ z)⟩
  choose y hy using hmin
  refine ⟨fun x => L (splice J (y x) x), ?_, fun _ => hL _, ?_, ?_⟩
  · intro a b hab
    have he (z) : splice J z a = splice J z b := by
      funext i
      by_cases hi : i ∈ J
      · simp [splice, hi]
      · simp [splice, hi, hab i (Finset.mem_compl.mpr hi)]
    exact le_antisymm ((hy a (y b)).trans_eq (congrArg L (he _)))
      ((hy b (y a)).trans_eq (congrArg L (he _).symm))
  · intro a
    have he : splice J a a = a := by funext i; simp [splice]
    exact (hy a a).trans_eq (congrArg L he)
  · intro a
    have hh := h a (splice J (y a) a) (fun _ hi => (ite_eq_right (Finset.mem_compl.mp hi)).symm)
    have hp := exp_le_exp.mpr (sub_le_iff_le_add.mp hh)
    rwa [exp_add, exp_log (hL _), exp_log (hL _)] at hp

/-- A uniform relative comparison against arbitrary positive exterior
weights. The center observable itself may have either sign. -/
def ExteriorComparison (p : Law (I → A)) (J : Finset I) (f : (I → A) → ℝ) (d : ℝ) : Prop :=
  ∀ G : (I → A) → ℝ, Reads Jᶜ G → (∀ x, 0 < G x) →
    |p.mean (fun x => f x * G x) - p.mean f * p.mean G| ≤ d * p.mean G

theorem ExteriorComparison.tilt {p : Law (I → A)} (hc : ExteriorComparison p J f d)
    (hr : Reads Jᶜ L) (hL : ∀ x, 0 < L x) :
    |(p.tilt L hL).mean f - p.mean f| ≤ d := by
  have hpos := p.mean_pos hL
  rw [p.tilt_mean hL, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  simpa only [mul_comm] using hc L hr hL

/-- Actual posterior mean given an arbitrary coarse record. The
right side depends only on the effect of the protected entries and
the original exterior comparison. -/
theorem ExteriorComparison.posterior {B : Type*} [Fintype B] {p : Law (I → A)}
    (hc : ExteriorComparison p J f d) (hf : ∀ x, |f x| ≤ 1)
    (T : (I → A) → Law B) (b : B)
    (hosc : LogOscillation J (fun x => (T x).mass b) ε) :
    |(p.posterior T b).mean f - p.mean f| ≤ exp ε - 1 + d := by
  obtain ⟨G, hr, hG, hlo, hhi⟩ := hosc.exterior (fun x => (T x).positive b)
  have hgap := p.tilt_compare (fun x => (T x).positive b) hG hlo hhi hf
  exact (abs_sub_le _ ((p.tilt G hG).mean f) _).trans
    (add_le_add hgap (hc.tilt hr hG))

end UniqueCFT.Report
end
