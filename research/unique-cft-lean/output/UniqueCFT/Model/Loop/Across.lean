module

public import UniqueCFT.Model.Loop.RadialCut
public import UniqueCFT.Model.Loop.RegularDense
public import UniqueCFT.Model.Loop.SubLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer of the two large radial envelopes on the actual mesh.
The result for arbitrary separated subwindows follows by restricting
a complete reading. No uniformity in the two slopes is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve GNS.Spectrum
open Geometry.Collar.Band Set Metric Narrow Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {v ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p ξ μ}
    {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α v) (hα : 0 < α)

include h hα

theorem large_transfer {t u d : ℝ} (g : Sector t u) (hd : 0 < d) (hu : d ≤ u/4) :
    Transfers (planeEntropy ν) (exp ∘ v) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 1)
        (large 1 t u d false) (large 1 t u d true) := by
  let a := min (u/128) (min ((1-t)/256) (d/4))
  have ha : 0 < a := lt_min (div_pos g.vertical (by norm_num))
    (lt_min (div_pos (sub_pos.mpr g.t_lt) (by norm_num)) (by positivity))
  have ha₁ : a ≤ u/128 := min_le_left _ _
  have ha₂ : a ≤ (1-t)/256 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a ≤ d/4 := (min_le_right _ _).trans (min_le_right _ _)
  have ha' : 2*a < 1 := by linarith only [ha₁,g.u_le]
  have hw := large_windows t u one_pos hd
  have hc := large_cover g one_pos hd hu
  have he := h.large_exact (x := t) (u := u) one_pos hd
  apply h.regular_dense hα hw ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)
    (hc false) (hc true) he ha (show a < (1+1/128)*a by linarith only [ha])
  apply radial_regular h g ha ha' (largeHull_open 1 t u d)
    (fun _ hk => large_shrink one_pos hd hk) (fun _ hz => large_axis one_pos hd hz)
  intro ρ hρ
  have hm : ρ ≤ 2*a := by linarith only [hρ.2,ha]
  have hs := g.outer_size one_pos (ha.trans_le hρ.1)
    (by linarith only [hm,ha₁]) (by linarith only [hm,ha₂])
  have hv := (large_across 1 t u hd).weaken (show ρ ≤ d*1/2 by linarith only [hm,ha₃])
  apply hs.exterior_cut h ha hρ hv hw (hc false) (hc true) _ he
  rw [union_comm _ (ball (0:ℂ) 1),← union_assoc]
  exact large_seam _ _ _ _

theorem unit_across : GNS.UnitAcross hμ hR v :=
  h.unit_of_large (fun hg hd hu => h.large_transfer hα hg hd hu)

end UniqueCFT.FixedArmLimit
end
