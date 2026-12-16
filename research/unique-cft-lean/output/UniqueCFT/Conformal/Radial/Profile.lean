module

public import UniqueCFT.Conformal.Radial.Transfer
public import UniqueCFT.Conformal.Radial.Mode

/-! A radial mode has a well-defined insertion profile independent
of the small sphere on which it is read. The functional is only
assumed linear on bounded windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory QFTInfra.Foundation Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp log)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r s q d ρ R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {x : Ambient μ} {c : Point 2}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def readAt (T : Ambient μ →L[ℝ] F) (c : Point 2) (r : ℝ) : Space μ →L[ℝ] F :=
  (T.comp (place hμ hs c r).toContinuousLinearMap).comp (sphere μ).subtypeL

theorem readAt_norm (T : Ambient μ →L[ℝ] F) (c : Point 2) (r : ℝ) :
    ‖readAt hμ hs T c r‖ ≤ ‖T‖ := by
  apply (readAt hμ hs T c r).opNorm_le_bound (norm_nonneg _)
  intro w
  exact (T.le_opNorm (place hμ hs c r w.val)).trans_eq (congrArg (‖T‖ * ·) ((place hμ hs c r).norm_map w.val))

namespace LocalFunctional

variable (h : LocalFunctional μ F ρ) (hcf : IsConformalField μ Δ) {w : Space μ}

def profile (d r : ℝ) (w : Space μ) (c : Point 2) : F :=
  (r^d)⁻¹ • h.value (place hμ hs c r w.val)

theorem readAt_eq {T : Ambient μ →L[ℝ] F}
    (hT : ∀ x ∈ localSpace μ (inside R), h.value x = T x)
    (hr : 0 < r) (hc : r + radius c ≤ R) (w : Space μ) :
    h.value (place hμ hs c r w.val) = readAt hμ hs T c r w := by
  have hh : insideAt c r ⊆ inside R :=
    (insideAt_contained c r).trans fun _ hx => lt_of_lt_of_le hx hc
  exact hT _ (localSpace_mono μ hh (place_inside hμ hs c hr (below_inside μ w.property)))

theorem mode_shrink (hw : Mode hcf.1 d w) (hr : 0 < r) (hr' : r ≤ ρ)
    (hq : 0 < q) (hq' : q ≤ 1) (c : Point 2) :
    h.value (place hμ hcf.1 c (r*q) w.val) =
      q^d • h.value (place hμ hcf.1 c r w.val) := by
  rw [h.read_shrink hμ hcf c hr hr' hq hq',hw _ (neg_nonneg.mpr
    (Real.log_nonpos hq.le hq')),neg_neg,← Real.rpow_def_of_pos hq]
  exact h.read_smul hμ hcf.1 c hr _ _

theorem profile_smaller (hw : Mode hcf.1 d w) (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ ρ)
    (c : Point 2) :
    h.profile hμ hcf.1 d s w c = h.profile hμ hcf.1 d r w c := by
  have hr₀ := hs.trans_le hsr
  have he := h.mode_shrink hμ hcf hw hr₀ hr (div_pos hs hr₀) ((div_le_one hr₀).mpr hsr) c
  rw [mul_div_cancel₀ s hr₀.ne',Real.div_rpow hs.le hr₀.le] at he
  rw [profile,profile,he,smul_smul,div_eq_mul_inv,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hs d).ne']

theorem profile_eq (hw : Mode hcf.1 d w) (hr : 0 < r) (hr' : r ≤ ρ)
    (hs : 0 < s) (hs' : s ≤ ρ) (c : Point 2) :
    h.profile hμ hcf.1 d s w c = h.profile hμ hcf.1 d r w c := by
  rcases le_total s r with hsr|hrs
  · exact h.profile_smaller hμ hcf hw hs hsr hr' c
  exact (h.profile_smaller hμ hcf hw hr hrs hs' c).symm

theorem read_profile (hw : Mode hcf.1 d w) (hr : 0 < r) (hr' : r ≤ ρ)
    (hs : 0 < s) (hs' : s ≤ ρ) (c : Point 2) :
    h.value (place hμ hcf.1 c s w.val) = s^d • h.profile hμ hcf.1 d r w c := by
  rw [← h.profile_eq hμ hcf hw hr hr' hs hs' c,profile,
    smul_inv_smul₀ (Real.rpow_pos_of_pos hs d).ne']

theorem profile_periodic (hp : h.Periodic hμ) (hr : 0 < r) (d : ℝ) (w : Space μ)
    (v : Fin 3 → ℤ) (c : Point 2) :
    h.profile hμ hs d r w (c + fun i => (v i : ℝ)) = h.profile hμ hs d r w c := by
  have hi := localSpace_mono μ (insideAt_contained c r)
    (place_inside hμ hs c hr (below_inside μ w.property))
  have he := hp v _ _ hi
  rw [place_apply,shiftLp_add,add_comm _ c] at he
  rw [profile,profile,place_apply,place_apply,he]

end LocalFunctional
end UniqueCFT.Radial
end
