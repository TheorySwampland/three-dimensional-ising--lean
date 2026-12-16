module

public import UniqueCFT.Lattice.Signed.LiftSample
public import UniqueCFT.Analysis.Signed.Convergence
public import UniqueCFT.Analysis.Signed.Truncation

/-!
# Transferring a signed determinant to the limiting field

A different fine mesh can be used at every accuracy. Each step of the
simultaneous approximation occurs on the same coupling. After obtaining
the square-integrable estimate there, return to the original law and
remove the integrability cutoff.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter MeasureTheory Coupling Transfer QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V : Set (Point 2)} {C D : ℝ}

private theorem approx_limit {E : Type*} [MetricSpace E] {u : ℕ → E} {v : E}
    (hu : ∀ k : ℕ, dist (u k) v ≤ 1 / ((k : ℝ) + 1)) : Tendsto u atTop (𝓝 v) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hu tendsto_one_div_add_atTop_nhds_zero_nat)

theorem square_of_physical (w : Realization ν p a μ)
    (he : ∀ᶠ n in atTop, Physical ν (a n) U V C D) :
    SquareEstimate (localField U) (localField V) μ.toMeasure C D := by
  constructor
  · intro F H hf hh hF hH
    have hs (k : ℕ) : ∃ u v : Lp ℝ 2 (law μ),
        dist u (bulkMap μ (hF.toLp F)) ≤ 1 / ((k : ℝ) + 1) ∧
        dist v (bulkMap μ (hH.toLp H)) ≤ 1 / ((k : ℝ) + 1) ∧ Pair (law μ) C u v := by
      have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨n, hn, ⟨u, f, lf, lu, du⟩, ⟨v, h, lh, lv, dv⟩⟩ :=
        (he.and ((hf.approx hF w _ hε).and (hh.approx hH w _ hε))).exists
      exact ⟨u, v, du, dv, (lu.pair lv (w.measure n)).mpr (hn.pair lf lh)⟩
    choose u v du dv hp using hs
    apply ((lift_field hF).pair (lift_field hH) (limit_law μ)).mp
    exact pair_of_tendsto (approx_limit du) (approx_limit dv) (Eventually.of_forall hp)
  · intro F G H J hf hg hh hj hF hG hH hJ
    have hs (k : ℕ) : ∃ u v x y : Lp ℝ 2 (law μ),
        dist u (bulkMap μ (hF.toLp F)) ≤ 1 / ((k : ℝ) + 1) ∧
        dist v (bulkMap μ (hG.toLp G)) ≤ 1 / ((k : ℝ) + 1) ∧
        dist x (bulkMap μ (hH.toLp H)) ≤ 1 / ((k : ℝ) + 1) ∧
        dist y (bulkMap μ (hJ.toLp J)) ≤ 1 / ((k : ℝ) + 1) ∧ Minor (law μ) D u v x y := by
      have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨n, hn, ⟨u, f, lf, lu, du⟩, ⟨v, g, lg, lv, dv⟩,
        ⟨x, h, lh, lx, dx⟩, ⟨y, j, lj, ly, dy⟩⟩ :=
        (he.and ((hf.approx hF w _ hε).and ((hg.approx hG w _ hε).and
          ((hh.approx hH w _ hε).and (hj.approx hJ w _ hε))))).exists
      exact ⟨u, v, x, y, du, dv, dx, dy,
        (lu.minor lv lx ly (w.measure n)).mpr (hn.det lf lg lh lj)⟩
    choose u v x y du dv dx dy hp using hs
    apply ((lift_field hF).minor (lift_field hG) (lift_field hH) (lift_field hJ) (limit_law μ)).mp
    exact minor_of_tendsto (approx_limit du) (approx_limit dv) (approx_limit dx)
      (approx_limit dy) (Eventually.of_forall hp)

theorem estimate_of_physical (hμ : IsSubsequentialScalingLimit ν p a μ) (hC : 0 ≤ C)
    (he : ∀ᶠ n in atTop, Physical ν (a n) U V C D) :
    Estimate μ.toMeasure (localField U) (localField V) C D := by
  obtain ⟨s, hs, ⟨w⟩⟩ := exists_realization hμ
  exact (square_of_physical w (hs.tendsto_atTop.eventually he)).extend hC

end UniqueCFT.Signed

end
