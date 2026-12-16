module

public import UniqueCFT.Lattice.FiniteArm.Charge
public import UniqueCFT.Selection.Kernel.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common dyadic cap payment on the lattice sequence. The resulting
integral bound depends on the polygon bound, the strip constant and
the bound on the selected times, independently of the particular law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter MeasureTheory Set Real Loop
open QFTModel.Ising3D
open scoped ENNReal

variable {ν : CriticalState} {t : ℕ → ℝ} {α p γ B D C : ℝ}

def windowCost (ν : CriticalState) (t : ℕ → ℝ) (C s : ℝ) :=
  windowTerm ν t C 0 s + ∑' n, windowTerm ν t C n s

def windowBound (α γ B D C : ℝ) :=
  (B*(1+D) + C) + ((1-annulusRatio α γ)⁻¹*(B*(1+D)) + (1-tailRatio (2*α))⁻¹*C)

theorem windowBound_nonneg (hγ : 2*α < 1-γ) (ha : α < 1/2)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) : 0 ≤ windowBound α γ B D C := by
  have := sub_pos.mpr (annulusRatio_lt hγ)
  have := sub_pos.mpr (tailRatio_lt (show 2*α < 1 by linarith))
  unfold windowBound
  positivity

theorem PolygonMean.window_series (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (ha : α < 1/2) (hγ : 2*α < 1-γ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D) :
    (∀ᵐ s, Summable (fun n => windowTerm ν t C n s)) ∧
    Budget α (windowBound α γ B D C) (windowCost ν t C) := by
  have hp : 0 ≤ annulusRatio α γ := by unfold annulusRatio; positivity
  have hs := ((hasSum_geometric_of_lt_one hp (annulusRatio_lt hγ)).mul_right
    (B*(1+D))).add ((hasSum_geometric_of_lt_one (tailRatio_pos _).le
      (tailRatio_lt (show 2*α < 1 by linarith))).mul_right C)
  obtain ⟨hm,hi⟩ := Budget.series (h.term hα hB hD hC hb) hs
  have hu := h.term hα hB hD hC hb 0
  rw [pow_zero,one_mul,pow_zero,one_mul] at hu
  exact ⟨hm,(hu.mean.add hi.mean).budget hα (hu.measurable.add hi.measurable)
    (fun s => add_nonneg (hu.nonneg s) (hi.nonneg s))⟩

theorem PolygonMean.window_radii (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (ha : α < 1/2) (hγ : 2*α < 1-γ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      (∀ j, secantEnvelope ν t (dyadic j) (log r) ≠ ⊤) ∧
      Summable (fun n => windowFee ν t C n (4^n*r)) := by
  apply ae_exp_iff.mp
  have hf : ∀ᵐ s, ∀ j, secantEnvelope ν t (dyadic j) s ≠ ⊤ :=
    ae_all_iff.mpr fun j => (h.envelope hα hB hD hb (dyadic_pos j) (dyadic_one j)).1
  filter_upwards [hf,(h.window_series hα ha hγ hB hD hC hb).1] with s hs hu
  rw [log_exp]
  exact ⟨hs,hu⟩

theorem windowCost_log {r : ℝ} (hr : 0 < r) :
    windowCost ν t C (log r) = windowFee ν t C 0 r +
      ∑' n, windowFee ν t C n (4^n*r) := by
  simp only [windowCost,windowTerm,exp_log hr,pow_zero,one_mul]

end UniqueCFT.Selection.FiniteArm
end
