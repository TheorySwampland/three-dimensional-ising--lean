module

public import UniqueCFT.Conformal.Radial.BallMarkov
public import UniqueCFT.Conformal.Radial.Functional
public import UniqueCFT.Conformal.Radial.Semigroup
import Mathlib.Tactic.Abel

/-! Reading a localized insertion at a smaller radius can be done
entirely on a fixed sphere. The same identity applies to eccentric
contractions, so translating a mode requires no spatial derivative
of the original random variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory QFTInfra.Foundation Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos log)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R q ρ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {x : Ambient μ} {c z : Point 2}

theorem place_move (hr : 0 < r) (hq : 0 < q) (c : Point 2) (x : Ambient μ) :
    place hμ hs c r (move hs (-log q) x) = place hμ hs c (r*q) x := by
  rw [place_apply,place_apply,← move_add,Real.log_mul hr.ne' hq.ne',neg_add]

theorem place_around (hq : 0 < q) (hr : 0 < r) (c z : Point 2) (R : ℝ) (x : Ambient μ) :
    place hμ hs z R (move hs (-log q) (unplace hμ hs z R (place hμ hs c r x))) =
      place hμ hs (z + q • (c-z)) (q*r) x := by
  rw [place_apply,unplace_apply,place_apply,place_apply,← move_add,← move_add,
    show -log R + -log q + log R = -log q by abel,shiftLp_add,move_shift,
    neg_neg,Real.exp_log hq,shiftLp_add,← move_add,Real.log_mul hq.ne' hr.ne',neg_add,
    sub_eq_neg_add]

namespace LocalFunctional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : LocalFunctional μ F ρ) (hcf : IsConformalField μ Δ)

theorem read_linear (c : Point 2) (hr : 0 < r) :
    ∃ T : Space μ →L[ℝ] F, ∀ w : Space μ, h.value (place hμ hs c r w) = T w := by
  obtain ⟨T,hT⟩ := h.extension c r
  refine ⟨(T.comp (place hμ hs c r).toContinuousLinearMap).comp (sphere μ).subtypeL,?_⟩
  exact fun w => hT _ (place_inside hμ hs c hr (below_inside μ w.property))

theorem read_smul (c : Point 2) (hr : 0 < r) (b : ℝ) (w : Space μ) :
    h.value (place hμ hs c r (b • w.val)) = b • h.value (place hμ hs c r w.val) := by
  obtain ⟨T,hT⟩ := h.read_linear hμ hs c hr
  exact (hT (b • w)).trans ((map_smul T b w).trans (congrArg (b • ·) (hT w).symm))

theorem transfer (c : Point 2) (hr : 0 < r) (hr' : r ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ localSpace μ (inside 1)) :
    h.value (place hμ hcf.1 c r (move hcf.1 t x)) =
      h.value (place hμ hcf.1 c r (S hcf.1 t ((sphere μ).orthogonalProjectionOnto x)).val) := by
  rw [h.project c r hr hr' _ (place_inside hμ hcf.1 c hr (inward hcf.1 ht hx)),
    place_projection hμ hcf.1 c hr,S_project hμ hcf ht hx]
  rfl

theorem read_shrink (c : Point 2) (hr : 0 < r) (hr' : r ≤ ρ)
    (hq : 0 < q) (hq' : q ≤ 1) (w : Space μ) :
    h.value (place hμ hcf.1 c (r*q) w.val) =
      h.value (place hμ hcf.1 c r (S hcf.1 (-log q) w).val) := by
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le hq')
  rw [← place_move hμ hcf.1 hr hq]
  have he : (sphere μ).orthogonalProjectionOnto w.val = w :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr w.property)
  rw [h.transfer hμ hcf c hr hr' ht (below_inside μ w.property),he]

theorem read_around (hR : 0 < R) (hR' : R ≤ ρ) (hr : 0 < r)
    (hi : r + radius (c-z) ≤ R) (hq : 0 < q) (hq' : q ≤ 1) (w : Space μ) :
    h.value (place hμ hcf.1 (z+q • (c-z)) (q*r) w.val) =
      h.value (place hμ hcf.1 z R (S hcf.1 (-log q) ((sphere μ).orthogonalProjectionOnto
        (unplace hμ hcf.1 z R (place hμ hcf.1 c r w.val)))).val) := by
  rw [← place_around hμ hcf.1 hq hr c z R]
  apply h.transfer hμ hcf z hR hR' (neg_nonneg.mpr (Real.log_nonpos hq.le hq'))
  exact unplace_inside hμ hcf.1 hR (localSpace_mono μ (insideAt_subset hi)
    (place_inside hμ hcf.1 c hr (below_inside μ w.property)))

end LocalFunctional
end UniqueCFT.Radial
end
