module

public import UniqueCFT.Conformal.Pressure.Budget.Dyadic
public import UniqueCFT.Conformal.Pressure.Budget.Window
import Mathlib.Tactic.FieldSimp

/-! A single proportion selects isolated radii for all dyadic widths
of a fixed pair of rails. All exceptional sets may be removed at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Real MeasureTheory Set Selection

theorem ae_mul {P : ℝ → Prop} (hp : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P (r*a) := by
  apply ae_exp_iff.mp
  have hh := (measurePreserving_add_left (volume : Measure ℝ) (log a)).quasiMeasurePreserving.ae
    (ae_exp_iff.mpr hp)
  filter_upwards [hh] with s hs
  simpa only [exp_add,exp_log ha,mul_comm a] using hs

theorem ae_dyadic {P : ℝ → Prop} (hp : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ n j : ℕ, P (r*(a/2^n*2^j)) :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_mul hp (by positivity)

theorem choose_ratio {P Q : ℝ → Prop} {a : ℝ} (ha : 0 < a)
    (hp : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r)
    (hq : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Q r) :
    ∃ κ ∈ Ioo (W 1/32) (W 1/16), Q (κ*a) ∧ ∀ n j : ℕ, P (κ*(a/2^n*2^j)) := by
  let I := Ioo (W 1/32) (W 1/16)
  have h := W_pos one_pos
  have hi : I ⊆ Ioi (0:ℝ) :=
    fun _ hx => lt_trans (by positivity : 0 < W 1/32) hx.1
  have hm := isOpen_Ioo.measure_pos (μ := volume)
    (nonempty_Ioo.mpr (by linarith : W 1/32 < W 1/16))
  have : NeZero (volume.restrict I) := ⟨mt Measure.restrict_eq_zero.mp hm.ne'⟩
  exact ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hi ((ae_mul hq ha).and (ae_dyadic hp ha)))).exists

theorem ratio_mem {κ ρ : ℝ} (hk : κ ∈ Ioo (W 1/32) (W 1/16)) (hρ : 0 < ρ) :
    κ*ρ ∈ Ioo (W ρ/32) (W ρ/16) := by
  have he : W ρ = W 1 * ρ := by unfold W; ring
  rw [he]
  constructor
  · linarith only [mul_lt_mul_of_pos_right hk.1 hρ]
  · linarith only [mul_lt_mul_of_pos_right hk.2 hρ]

end UniqueCFT.Entropy.Pressure.Budget
end
