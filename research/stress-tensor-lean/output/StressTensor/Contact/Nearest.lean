module

public import StressTensor.Contact.Principal
public import StressTensor.Agreement.Far
import Mathlib.Tactic.Ring

/-! Pair an odd, magnetically neutral local reading with all remaining
magnetic windows. Only its first absolute moment and a bound against
a fourth-moment test are needed. The reading need not factor into a
spin function times a one-ring observable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Agreement (FiniteSpin replace_product far_sum)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t l r s : ℕ} {R M a Z : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ} {G : Fin m → Observable}
    {F : Observable} {o : Origin ν}

def localCost (c : Control ν ℓ m R M) (a Z : ℝ) (t : ℕ) :=
  c.P / (t:ℝ)^3 * (c.weight * amplitude ν a Z t)

structure Nearest (o : Origin ν) (c : Control ν ℓ m R M) (a Z : ℝ) (t : ℕ)
    (F : Observable) : Prop where
  support : SpinLocal (box t) F
  neutral : (∫ σ, F σ ∂ν.val.toMeasure) = 0 ∧ o.L F = 0
  mass : size ν F ≤ localCost c a Z t
  test : ∀ {H : Observable} {d : ℝ}, Level ν H 2 d →
    |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤ localCost c a Z t * d

theorem nearest_product {P W : Observable}
    (hP : SpinLocal (box t) P) (hW : SpinLocal (box t) W)
    (hp : Level ν P 1 (c.P / (t:ℝ)^3))
    (hw : Level ν W 1 (c.weight * amplitude ν a Z t))
    (hw' : Level ν W 2 (c.weight * amplitude ν a Z t))
    (he : (∫ σ, P σ * W σ ∂ν.val.toMeasure) = 0 ∧ o.L (fun σ => P σ * W σ) = 0) :
    Nearest o c a Z t (fun σ => P σ * W σ) := by
  refine ⟨hP.mul hW,he,hp.abs_mul hw,fun hH => ?_⟩
  simpa only [localCost,mul_assoc] using hp.pair (hw'.mul_two hH)

def paired (ν : CriticalState) (F : Observable) (I : Finset (Fin m)) (G : Fin m → Observable) :=
  ∫ σ, F σ * (∏ j ∈ I, G j σ) ∂ν.val.toMeasure

def afar (ν : CriticalState) (F : Observable) (w : Fin m → Site → ℝ)
    (I : Finset (Fin m)) (n l : ℕ) :=
  paired ν F I (fun j => leg (w j) l n)

namespace Nearest

variable (p : Nearest o c a Z t F)
include p

theorem finite : FiniteSpin F := ⟨_,p.support⟩

theorem afar_zero (w : Fin m → Site → ℝ) (I : Finset (Fin m)) (hl : n ≤ l) :
    afar ν F w I n l = 0 := by
  rcases I.eq_empty_or_nonempty with hI|⟨j,hj⟩
  · simp only [afar,paired,hI,Finset.prod_empty,mul_one,p.neutral.1]
  have he (σ : SpinConfiguration) : (∏ i ∈ I, leg (w i) l n σ) = 0 :=
    Finset.prod_eq_zero hj (leg_empty hl σ)
  simp only [afar,paired,he,mul_zero,integral_zero]

variable (h : Sample c a Z n w A)
include h

theorem crowded (j : Fin m) (ht : 0 < t) (hu : a*t ≤ 1) (hr : r ≤ t)
    (hg : Between w n s (c.b*t) G) (I : Finset (Fin m)) :
    |∫ σ, F σ * (leg (w j) r n σ - leg (w j) (c.b*t) n σ) *
      (∏ x ∈ I, G x σ) ∂ν.val.toMeasure| ≤ c.crowdedCost * c.step a t := by
  have hd := h.diff_bound j (hr.trans (c.widen t)) (Nat.mul_pos c.b_pos ht)
    (by decide : 0 < 4) (by decide)
  have hp := h.product_bound hg I (by decide : 0 < 4) (by decide)
  simp only [mul_assoc]
  exact (p.test (hd.mul_four hp)).trans (by
    simpa only [localCost,mul_assoc] using h.crowded_scale ht hu)

theorem widen (ht : 0 < t) (hu : a*t ≤ 1) (hg : Between w n s t G)
    (I : Finset (Fin m)) :
    |paired ν F I G - afar ν F w I n (c.b*t)| ≤
      I.card * (c.crowdedCost * c.step a t) := by
  refine replace_product ν I (X := G) (Y := fun j => leg (w j) (c.b*t) n)
    p.finite (fun j _ => ⟨_,hg.locality j⟩) (fun _ _ => leg_finite _ _ _) ?_
  intro j _ J hJ
  obtain ⟨r,_,hr,he⟩ := hg j
  rw [he]
  exact p.crowded h j ht hu hr (hg.extend (c.widen t) hJ) (I.erase j)

end Nearest
end StressTensor.Contact
end
