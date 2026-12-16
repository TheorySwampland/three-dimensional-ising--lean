module

public import UniqueCFT.Entropy.Inner.Radial.Cover
public import UniqueCFT.Entropy.Inner.Radial.Density
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The actual shell is the disjoint union of all cyclic images of
one radial chart. Every piece contributes the same integrated
pressure under a fixed conditioning polygon. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Set Real Geometry.Polygon MeasureTheory

variable {n : ℕ} {q s u M : ℝ} {S : Finset Site → ℝ}

theorem radialPiece_measurable (hn : 2 ≤ n) (hs : 0 < s) (q u : ℝ) (k : Fin (2*n)) :
    MeasurableSet (radialPiece n q s u k) := by
  have hm := (measurableSet_Ioc.prod measurableSet_Ioo).image_of_continuousOn_injOn
    (continuous_radialChart n q).continuousOn (radialChart_injOn (t := u) hn q hs)
  exact hm.image_of_continuousOn_injOn (rotation _).continuous.continuousOn
    (rotation _).injective.injOn

theorem radialPiece_integral (h : StripEntropy S M) (hn : 2 ≤ n) (hs : 0 < s)
    (hu : s ≤ u) (q r : ℝ) (k : Fin (2*n)) :
    (∫ z in radialPiece n q s u k, rootCost S (centered n q r) z) =
      ∫ t in s..u, arcDensity S n q r t := by
  let R := rotation (cycle n ^ k.val)
  have hm : MeasurableEmbedding R := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [radialPiece, R.measurePreserving.setIntegral_image_emb hm,
    ← arcDensity_integral h hn q r hs hu]
  exact integral_congr_ae (.of_forall (rootCost_centered_turn hn S q r k.val))

theorem shell_integral (h : StripEntropy S M) (hn : 2 ≤ n) (hs : 0 < s)
    (hu : s ≤ u) (hq : u ≤ q) (r : ℝ) :
    (∫ z in centered n q s \ centered n q u, rootCost S (centered n q r) z) =
      2 * n * ∫ t in s..u, arcDensity S n q r t := by
  have hi : IntegrableOn (rootCost S (centered n q r)) (centered n q s \ centered n q u) := by
    rw [funext (rootCost_eq_pressure h.submod h.site (window_centered _ _ _))]
    exact Repair.pressure_integrable h.site (window_centered _ _ _)
      ((window_centered _ _ _).sdiff (window_centered _ _ _))
  rw [radialPiece_cover hn hs hu hq, integral_iUnion_fintype
    (radialPiece_measurable hn hs q u) (radialPiece_disjoint hn hs hq)
    (fun k => hi.mono_set (radialPiece_subset hn hs hq k))]
  simp only [radialPiece_integral h hn hs hu, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
