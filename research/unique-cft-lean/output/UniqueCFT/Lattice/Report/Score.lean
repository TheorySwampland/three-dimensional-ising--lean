module

public import UniqueCFT.Lattice.Report.Bayes
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differentiating a finite record with respect to a common calibration
parameter. The derivative consists of a direct term and the sum of the
posterior covariances with the individual log-likelihood derivatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Law

variable {A B I : Type*} [Fintype A] [Fintype B] (p : Law A)

/-- Signed covariance in the current finite law. -/
def covariance (f g : A → ℝ) : ℝ :=
  p.mean (fun a => f a * g a) - p.mean f * p.mean g

theorem covariance_sum (s : Finset I) (f : A → ℝ) (g : I → A → ℝ) :
    p.covariance f (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, p.covariance f (g i) := by
  simp only [covariance, Finset.mul_sum, p.mean_sum, Finset.sum_sub_distrib]

theorem hasDerivAt_mean {F : ℝ → A → ℝ} {t : ℝ} {D : A → ℝ}
    (h : ∀ a, HasDerivAt (fun u => F u a) (D a) t) :
    HasDerivAt (fun u => p.mean (F u)) (p.mean D) t :=
  HasDerivAt.fun_sum fun a _ => (h a).const_mul (p.mass a)

/-- The score S is the derivative of the log-likelihood. -/
theorem hasDerivAt_tilt {L F : ℝ → A → ℝ} {S D : A → ℝ} {t : ℝ}
    (hp : ∀ u a, 0 < L u a)
    (hL : ∀ a, HasDerivAt (fun u => L u a) (L t a * S a) t)
    (hF : ∀ a, HasDerivAt (fun u => F u a) (D a) t) :
    HasDerivAt (fun u => (p.tilt (L u) (hp u)).mean (F u))
      ((p.tilt (L t) (hp t)).mean D + (p.tilt (L t) (hp t)).covariance (F t) S) t := by
  have hnum : HasDerivAt (fun u => p.mean (fun a => L u a * F u a))
      (p.mean (fun a => L t a * D a + L t a * (F t a * S a))) t := by
    apply p.hasDerivAt_mean
    intro a
    convert (hL a).fun_mul (hF a) using 1
    ring
  have hden := p.hasDerivAt_mean hL
  have hp' := (p.mean_pos (hp t)).ne'
  simp only [covariance, tilt_mean]
  convert hnum.fun_div hden hp' using 1
  rw [p.mean_add]
  field_simp
  ring

/-- Fine law after specifying a finite coarse record. Conditional
independence given the fine table is encoded by the product. -/
def observed (T : I → A → Law B) (s : Finset I) (b : I → B) : Law A :=
  p.tilt (fun a => ∏ i ∈ s, (T i a).mass (b i))
    (fun a => Finset.prod_pos fun i _ => (T i a).positive _)

/-- The derivative formula keeps each observed coarse site separate.
It is valid even for an exceptionally rare record. -/
theorem hasDerivAt_observed {T : ℝ → I → A → Law B} (s : Finset I) (b : I → B)
    {F : ℝ → A → ℝ} {S : I → A → ℝ} {D : A → ℝ} {t : ℝ}
    (hT : ∀ i ∈ s, ∀ a, HasDerivAt (fun u => (T u i a).mass (b i))
      ((T t i a).mass (b i) * S i a) t)
    (hF : ∀ a, HasDerivAt (fun u => F u a) (D a) t) :
    HasDerivAt (fun u => (p.observed (T u) s b).mean (F u))
      ((p.observed (T t) s b).mean D +
        ∑ i ∈ s, (p.observed (T t) s b).covariance (F t) (S i)) t := by
  classical
  rw [← covariance_sum]
  apply p.hasDerivAt_tilt _ _ hF
  intro a
  have hh := HasDerivAt.fun_finsetProd (fun i hi => hT i hi a)
  convert hh using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul _ _ hi]

end UniqueCFT.Report.Law
end
