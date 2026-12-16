module

public import UniqueCFT.Lattice.Inner.Radial.Formula
public import UniqueCFT.Entropy.Inner.Polygon.Arc

/-! At each vertex the incoming side supplies a whole tube, so the
physical drop dominates that of a single finite arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon

variable (ν : CriticalState) {n : ℕ} {q t θ : ℝ}

theorem radial_side_pos (hn : 2 ≤ n) (ht : exp t < q) :
    0 < side n q (exp t) :=
  mul_pos (mul_pos two_pos ((half_pos (turn_half hn).1).trans_le (tan_bounds hn).1))
    (sub_pos.mpr ht)

theorem capDrop_le_radialDrop (hn : 2 ≤ n) (ht : exp t < q) (hθ : θ ∈ Ioo 0 π) :
    capDrop (planeEntropy ν) (exp t) (side n q (exp t) / exp t) θ ≤
      radialDrop ν n q t θ := by
  have h := planeStripEntropy ν
  unfold capDrop radialDrop
  rw [← rootCost_tube h.submod h.site (exp_pos _) hθ, div_mul_cancel₀ _ (exp_pos _).ne']
  exact sub_le_sub_left (rootCost_antitone h.submod h.site (window_tube _ _ _).measurable
    (open_rounded _ _ _).measurableSet
    (tube_subset_rounded (by omega : 0 < n) (radial_side_pos hn ht).le _) _) _

theorem radialDrop_nonneg (hn : 2 ≤ n) (ht : exp t < q) (hθ : θ ∈ Ioo 0 π) :
    0 ≤ radialDrop ν n q t θ :=
  (capDrop_nonneg (planeStripEntropy ν).submod (planeStripEntropy ν).site (exp_pos _)
    (div_nonneg (radial_side_pos hn ht).le (exp_pos _).le) hθ).trans
    (capDrop_le_radialDrop ν hn ht hθ)

theorem integrable_radialDrop (n : ℕ) (q t a : ℝ) :
    IntegrableOn (radialDrop ν n q t) (Ioo 0 a) :=
  (integrable_const _).sub' (integrable_root_arc (planeStripEntropy ν).site
    (open_rounded _ _ _).measurableSet _ _)

theorem radial_cap_mass (t v : ℝ) :
    (∫ θ in Ioo 0 (π/2), capProfile (planeEntropy ν) (exp t) v θ) =
      straightLog (planeEntropy ν) t - residual ν (fun _ => 1) v t := by
  have hb := (planeStripEntropy ν).site
  have hc : IntegrableOn (capProfile (planeEntropy ν) (exp t) v) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_capProfile hb unitMask (exp t) v
  have hf : IntegrableOn (fullProfile (planeEntropy ν) (exp t)) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_fullProfile hb unitMask (exp t)
  simp only [residual,profileRemainder,one_mul,integral_sub hf hc,fullProfile_straight,
    sub_sub_cancel]

end UniqueCFT.Selection.FiniteArm
end
