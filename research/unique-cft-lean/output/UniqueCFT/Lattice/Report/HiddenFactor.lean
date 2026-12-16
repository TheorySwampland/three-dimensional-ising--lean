module

public import UniqueCFT.Lattice.Report.Hidden

/-! The weight of a pinned hidden state fixes its whole microscopic spin
cell and includes its private-coin probability. Leaving the cell free
sums exactly to the allowed coarse letter likelihood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern)
open Seam (cell)
open Collar (pin pin_integral normalizedAt_const normalizedAt_test)
open scoped Classical

theorem forgets_scaled_pin (ν : CriticalState) {D : Finset Site} (w : Pattern D)
    (c : ℝ) {ε : ℝ} (h : 0 ≤ ε) :
    Forgets ν D D (fun σ => c * pin w σ) ε := by
  intro B _ L M f _ _ hf _ _ _ hp hq
  have he (N : SpinConfiguration → ℝ)
      (hn : 0 < ∫ σ, N σ * (c * pin w σ) ∂ν.val.toMeasure) :
      weightedMean ν (fun σ => N σ * (c * pin w σ)) f = f (extendSpin D w) := by
    have h' : (fun σ => N σ * (c * pin w σ)) = fun σ => (N σ * c) * pin w σ :=
      funext fun _ => (mul_assoc _ _ _).symm
    rw [h'] at hn ⊢
    exact (givenPins_eq_weighted ν w _ f).symm.trans ((normalizedAt_test ν w _ f).symm.trans
      (normalizedAt_const ν w (hn.trans_eq (pin_integral ν w _)) hf))
  rwa [he L hp, he M hq, sub_self, abs_zero]

namespace Hidden

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V)

/-- A free cell, or an exact pin of all its hidden coordinates. -/
def weight (i : Site) (b : P.menu.A) (u : Option (H.State i)) (σ : SpinConfiguration) : ℝ :=
  match u with
  | none => ((V.copies i).kernel σ).mass b
  | some v => H.atom i b v * pin v.1 σ

theorem weight_sum (i : Site) (b : P.menu.A) (σ : SpinConfiguration) :
    ∑ u : H.State i, H.weight i b (some u) σ = H.weight i b none σ := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem (readPattern (cell D i) σ) (Finset.mem_univ _) ?_]
  · simp only [weight, pin, ite_true, mul_one]
    exact H.sum_atom i b σ
  · intro w _ hw
    simp [weight, pin, Ne.symm hw]

theorem weight_factor (i : Site) (b : P.menu.A) (u : Option (H.State i)) :
    CellFactor ν (D:ℝ)⁻¹ P.r D i (H.weight i b u) (Reach.rate / 196) := by
  cases u with
  | none => exact V.admissible i b
  | some v =>
    have := V.pos
    have he := Reach.rate_pos
    exact ⟨cell D i, Seam.core_subset_cell (by positivity) (inv_mul_cancel₀ (by positivity))
      P.positive (P.width.trans (P.buffer.trans P.inside)) i, Finset.Subset.refl _,
      fun σ τ h => congrArg (H.atom i b v * ·) (Collar.pin_local v.1 σ τ h),
      fun σ => mul_nonneg (H.atom_pos i b v).le (Collar.pin_nonneg v.1 σ),
      forgets_scaled_pin ν v.1 _ (by positivity)⟩

theorem weight_nonneg (i : Site) (b : P.menu.A) (u : Option (H.State i))
    (σ : SpinConfiguration) : 0 ≤ H.weight i b u σ :=
  (H.weight_factor i b u).choose_spec.2.2.2.1 σ

theorem weight_local (i : Site) (b : P.menu.A) (u : Option (H.State i)) :
    SpinLocal (cell D i) (H.weight i b u) :=
  (H.weight_factor i b u).locality

end Hidden
end UniqueCFT.Report
end
