module

public import UniqueCFT.Lattice.Report.Letter
public import UniqueCFT.Lattice.Signed.Pattern
import Mathlib.Tactic.FieldSimp

/-! A common spin reversal preserves the true density and its per-letter
row deviation. Independently splitting any output into positive pieces
also leaves its posterior unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern)
open scoped Classical

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem Law.posterior_proportional (p : Law X) {T : X → Law A} {S : X → Law B}
    {a : A} {b : B} {c : ℝ} (hc : 0 < c) (h : ∀ x, (S x).mass b = c * (T x).mass a) :
    p.posterior S b = p.posterior T a := by
  ext x
  rw [Law.posterior_mass, Law.posterior_mass, h, Law.bind_mass, Law.bind_mass]
  simp_rw [h, Law.mean_const_mul]
  rw [mul_left_comm, mul_div_mul_left _ _ hc.ne']

theorem loss_proportional (p : Law X) (q : Law Y) (W : X × Y → ℝ)
    {T : X → Law A} {S : X → Law B} {a : A} {b : B} {c : ℝ}
    (hc : 0 < c) (h : ∀ x, (S x).mass b = c * (T x).mass a) :
    loss p q S W b = loss p q T W a := by
  rw [loss, loss, p.posterior_proportional hc h]

variable {s t : Finset Site} (ν : CriticalState)

theorem microscopic_reverse (x : Pattern s) :
    (microscopic ν s).mass (reversePattern x) = (microscopic ν s).mass x :=
  pattern_mass_flip ν x

theorem kernel_reverse (x : Pattern s) (y : Pattern t) :
    kernel ν s t (reversePattern x, reversePattern y) = kernel ν s t (x, y) := by
  simp only [kernel, Entropy.Transfer.pair, microscopic_reverse]
  exact congrArg (· / _) (pattern_joint_flip ν x y)

theorem mean_reverse (f : Pattern s → ℝ) :
    (microscopic ν s).mean (fun x => f (reversePattern x)) = (microscopic ν s).mean f := by
  let e : Equiv.Perm (Pattern s) := Function.Involutive.toPerm reversePattern reversePattern_reverse
  have he (x : Pattern s) : e x = reversePattern x := rfl
  rw [Law.mean, Law.mean, ← Equiv.sum_comp e (fun x => (microscopic ν s).mass x * f x)]
  simp only [he, microscopic_reverse]

theorem posterior_reverse (T : Pattern s → Law A) (a : A) (f : Pattern s → ℝ) :
    ((microscopic ν s).posterior (T ∘ reversePattern) a).mean f =
      ((microscopic ν s).posterior T a).mean (fun x => f (reversePattern x)) := by
  have he : ((microscopic ν s).bind (T ∘ reversePattern)).mass a =
      ((microscopic ν s).bind T).mass a := mean_reverse ν (fun x => (T x).mass a)
  apply mul_left_cancel₀ (((microscopic ν s).bind T).positive a).ne'
  rw [Law.posterior_mean, ← he, Law.posterior_mean]
  simp only [Function.comp_apply]
  rw [← mean_reverse ν (fun x => (T (reversePattern x)).mass a * f x)]
  simp only [reversePattern_reverse]

theorem loss_reverse (T : Pattern s → Law A) (a : A) (t : Finset Site) :
    loss (microscopic ν s) (microscopic ν t) (T ∘ reversePattern) (kernel ν s t) a =
      loss (microscopic ν s) (microscopic ν t) T (kernel ν s t) a := by
  rw [loss, loss, ← mean_reverse ν]
  simp_rw [posterior_reverse, kernel_reverse]

theorem field_reverse (p : NormalizationTest) (a : ℝ) (σ : SpinConfiguration) :
    normalizedMagnetization ν p a (fun i => !σ i) = -normalizedMagnetization ν p a σ := by
  have h : rawMagnetization a (fun i => !σ i) = -rawMagnetization a σ := by
    unfold rawMagnetization
    rw [← tsum_neg]
    apply tsum_congr
    intro i
    have hs : spinValue (fun j => !σ j) i = -spinValue σ i := by
      cases e : σ i <;> simp [spinValue, e]
    rw [spinAtom, spinAtom, hs, mul_neg, neg_smul]
  unfold normalizedMagnetization
  rw [h]
  exact smul_neg _ _

end UniqueCFT.Report
end
