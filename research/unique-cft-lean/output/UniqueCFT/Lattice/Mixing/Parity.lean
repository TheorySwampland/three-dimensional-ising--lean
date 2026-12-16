module

public import UniqueCFT.Lattice.Mixing.Measure
import Mathlib.Tactic.Linarith

/-!
# Spin symmetrization at one end

If one reading is even, only the even part of the other contributes to
their covariance. Locality and mirror oddness are preserved, and the
absolute first moment can only decrease.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack Observation

private theorem average_reversal {V : Type*} [Fintype V] (J : V → V → ℝ)
    (F : (V → Bool) → ℝ) :
    DSS.average J 0 (fun σ => F (fun x => !σ x)) = DSS.average J 0 F := by
  classical
  have hm (σ : V → Bool) : DSS.mass J 0 (fun x => !σ x) = DSS.mass J 0 σ := by
    simpa only [neg_zero] using DSS.mass_flip J 0 σ
  rw [DSS.average, DSS.average, ← DSS.flipEquiv.sum_comp]
  simp only [DSS.flipEquiv, Equiv.coe_fn_mk, hm, Bool.not_not]

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ} {ν : CriticalState}

theorem SpinLocal.reversal (lf : SpinLocal S F) : SpinLocal S (fun σ => F (fun x => !σ x)) :=
  fun _ _ he => lf _ _ fun x hx => congrArg Bool.not (he x hx)

theorem SpinLocal.integral_reversal (lf : SpinLocal S F) (ν : CriticalState) :
    (∫ σ, F (fun x => !σ x) ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  refine tendsto_nhds_unique (tendsto_box_average ν lf.reversal)
    ((tendsto_box_average ν lf).congr' ?_)
  filter_upwards [eventually_subset_box S] with N hn
  refine (average_reversal (coupling (graph (box N))) (Mixing.restrictSpin N F)).symm.trans ?_
  apply congrArg (DSS.average _ _)
  funext σ
  exact lf _ _ fun x hx => by simp [extendSpin, hn hx]

def evenPart (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  (F σ + F (fun x => !σ x)) / 2

theorem SpinLocal.evenPart (lf : SpinLocal S F) : SpinLocal S (evenPart F) := by
  intro σ τ h
  unfold Mixing.evenPart
  rw [lf σ τ h, lf (fun x => !σ x) (fun x => !τ x) (fun x hx => congrArg Bool.not (h x hx))]

theorem evenPart_even (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :
    evenPart F (fun x => !σ x) = evenPart F σ := by
  simp [evenPart, add_comm]

theorem evenPart_odd {o : Site} {i : Fin 3}
    (ho : ∀ σ, F (σ ∘ siteReflection o i) = -F σ) (σ : SpinConfiguration) :
    evenPart F (σ ∘ siteReflection o i) = -evenPart F σ := by
  unfold evenPart
  rw [ho, show (fun x => !(σ ∘ siteReflection o i) x) =
    (fun x => !σ x) ∘ siteReflection o i from rfl, ho, ← neg_add, neg_div]

theorem SpinLocal.integral_evenPart (lf : SpinLocal S F) (ν : CriticalState) :
    (∫ σ, Mixing.evenPart F σ ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  unfold Mixing.evenPart
  rw [integral_div, integral_add (lf.integrable _) (lf.reversal.integrable _),
    lf.integral_reversal ν]
  ring

theorem SpinLocal.integral_abs_evenPart (lf : SpinLocal S F) (ν : CriticalState) :
    (∫ σ, |Mixing.evenPart F σ| ∂ν.val.toMeasure) ≤ ∫ σ, |F σ| ∂ν.val.toMeasure := by
  rw [← lf.abs.integral_evenPart ν]
  apply integral_mono (lf.evenPart.abs.integrable _) (lf.abs.evenPart.integrable _)
  intro σ
  dsimp only [Mixing.evenPart]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

theorem of_evenPart_left {C : ℝ} (hc : 0 ≤ C)
    (lf : SpinLocal S F) (lh : SpinLocal T H) (eh : ∀ σ, H (fun x => !σ x) = H σ)
    (h : MixingBound ν.val.toMeasure (evenPart F) H C) :
    MixingBound ν.val.toMeasure F H C := by
  have he : (fun σ => evenPart F σ * H σ) = evenPart (fun σ => F σ * H σ) := by
    funext σ
    dsimp only [evenPart]
    rw [eh, div_mul_eq_mul_div, add_mul]
  rw [spin_mixing_iff ν lf.evenPart lh, he, (lf.product lh).integral_evenPart ν,
    lf.integral_evenPart ν] at h
  rw [spin_mixing_iff ν lf lh]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (lf.integral_abs_evenPart ν) hc)
    (integral_nonneg fun _ => abs_nonneg _))

end UniqueCFT.Mixing

end
