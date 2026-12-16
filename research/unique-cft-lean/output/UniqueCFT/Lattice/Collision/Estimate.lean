module

public import UniqueCFT.Lattice.Collision.Signal
import Mathlib.Tactic.Positivity

/-! Normalized predictions of the actual spin signal after an exterior Gaussian read. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision.Transfer

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit Mixing Contact Observation.Collision Overlap

variable {X B : Type*} [PseudoMetricSpace X] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {ν : CriticalState} {D : Finset Site} {a : ↥D → B} {r : X → Site}
    {e o : Site} {x y : X} {γ L R d w u gap : ℝ} {t k s U T : ℕ}
    (h : Transfer ν) (q : Calibration ν γ L)

private theorem scale_prediction {F : Test D} {b A A' : ℝ} {ξ : (↥D → Bool) → X → ℝ}
    (hF : Prediction (exteriorPrior a) ξ x gap F A) (hb : 0 ≤ b) (hle : b * A ≤ A') :
    Prediction (exteriorPrior a) ξ x gap (fun σ => b * F σ) A' :=
  (hF.const_mul b).mono le_rfl (by rwa [abs_of_nonneg hb])

theorem single_signal (hf : FreeBox a r x gap (r x) t) (he : latticeRadius e ≤ 2)
    (ht : Fits L R w t) (ht₀ : 4 ≤ t) :
    Prediction (exteriorPrior a) (signals ν D R r e).ξ x gap
      (fun σ => (signals ν D R r e).delta σ x) (h.costConstant q * w ^ (-1 - γ)) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  refine scale_prediction (hf.prediction ν R e (step_local D _ ht₀ he)
    (h.step hf.full ht₀ he)) (slope_pos ν hR).le ((h.normalized_step q ht).trans ?_)
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
    (Real.rpow_nonneg ht.width.le _)

omit [PseudoMetricSpace X] in
theorem reference_signal (hp : PairBox (r x) (r y) o t k)
    (hf : translate o (box k) ⊆ D) (he : latticeRadius e ≤ 2) (ht : Fits L R d t) :
    |(signals ν D R r e).pair x y| ≤ h.costConstant q * (d ^ (-1 : ℝ) * d ^ (-2 * γ)) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  have hn := mul_pos (slope_pos ν hR) (unit_pos ν R)
  simp only [signals, abs_mul, abs_of_pos (slope_pos ν hR), abs_of_pos (unit_pos ν R)]
  refine (mul_le_mul_of_nonneg_left (h.reference_le hp hf he) hn.le).trans
    ((h.normalized_reference q ht).trans ?_)
  have hd := ht.width
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)

theorem pair_signal (hf : FreeBox a r x gap o s) (he : latticeRadius e ≤ 2)
    (hp : PairBox (r x) (r y) o t k) (hsep : h.b * k ≤ s)
    (ht : Fits L R d t) (hs : Fits L R w s) (hscale : (k : ℝ) ≤ L * t) :
    Prediction (exteriorPrior a) (signals ν D R r e).ξ x gap
      ((signals ν D R r e).centeredPair x y)
      (h.costConstant q * (d ^ (-1 : ℝ) * w ^ (-2 * γ))) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  have htk := (Nat.le_add_left _ _).trans hp.left
  rw [signals_pair]
  refine scale_prediction (hf.prediction ν R e
    (centered_local (hp.mono (h.mono_radius hsep)) he) (h.centered_pair hp hf.full he hsep))
    (mul_pos (slope_pos ν hR) (unit_pos ν R)).le
    ((h.normalized_pair q ht hs htk hscale).trans ?_)
  have hd := ht.width
  have hw := hs.width
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)

variable {g : Geometry} {z : Fin 3 → X}

theorem centered_signal (hi : g.isolated z 0 1)
    (hf : FreeBox a r (z 0) gap o T) (he : latticeRadius e ≤ 2)
    (hp : PairBox (r (z 0)) (r (z 1)) o t k)
    (hsep : h.b * k ≤ s) (ha : 2 * s ≤ latticeRadius (r (z 2) - o))
    (hz : latticeRadius (r (z 2) - o) + s ≤ U) (hfar : h.b * U ≤ T)
    (ht : Fits L R d t) (hs : Fits L R w s) (hT : Fits L R u T)
    (hscale : (k : ℝ) ≤ L * t) (hscale' : (U : ℝ) ≤ L * s) :
    Prediction (exteriorPrior a) (signals ν D R r e).ξ (z 0) gap
      ((signals ν D R r e).triple g z)
      (h.costConstant q * (d ^ (-1 : ℝ) * w ^ (-2 * γ) * u ^ (-γ))) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  have htk := (Nat.le_add_left _ _).trans hp.left
  have hsU := (Nat.le_add_left _ _).trans hz
  have hUT := h.mono_radius hfar
  have hlocal : SpinLocal (inside D o T)
      (centeredTriple D (r (z 0)) (r (z 1)) (r (z 2)) e) :=
    (centered_local (hp.mono ((h.mono_radius hsep).trans (hsU.trans hUT))) he).mul
      (spin_local D ((Nat.le_add_right _ _).trans (hz.trans hUT)))
  rw [signals_centered_triple _ _ _ _ _ hi]
  refine scale_prediction (hf.prediction ν R e hlocal
    (h.centered_triple hp hf.full he hsep ha hz hfar))
    (mul_nonneg (slope_pos ν hR).le (sq_nonneg _))
    ((h.normalized_centered q ht hs hT htk hscale hsU hscale').trans ?_)
  have hd := ht.width
  have hw := hs.width
  have hu := hT.width
  exact mul_le_mul_of_nonneg_right
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity)

theorem raw_signal (hi : ¬g.isolated z 0 1)
    (hf : FreeBox a r (z 0) gap (r (z 0)) T) (he : latticeRadius e ≤ 2)
    (ht₀ : 4 ≤ t) (hxy : t + s ≤ latticeRadius (r (z 1) - r (z 0)))
    (hxz : t + s ≤ latticeRadius (r (z 2) - r (z 0)))
    (hyz : 2 * s ≤ latticeRadius (r (z 2) - r (z 1)))
    (hy : latticeRadius (r (z 1) - r (z 0)) + s ≤ U)
    (hz : latticeRadius (r (z 2) - r (z 0)) + s ≤ U) (hfar : h.b * U ≤ T)
    (ht : Fits L R d t) (hs : Fits L R w s) (hT : Fits L R u T)
    (hscale : (U : ℝ) ≤ L * t) :
    Prediction (exteriorPrior a) (signals ν D R r e).ξ (z 0) gap
      ((signals ν D R r e).triple g z)
      (h.costConstant q * (d ^ (-1 : ℝ) * w ^ (-2 * γ) * u ^ (-γ))) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  have htU : t ≤ U := by omega
  have hUT := h.mono_radius hfar
  have hlocal : SpinLocal (inside D (r (z 0)) T)
      (rawTriple D (r (z 0)) (r (z 1)) (r (z 2)) e) :=
    ((step_local D _ (ht₀.trans (htU.trans hUT)) he).mul
      (spin_local D ((Nat.le_add_right _ _).trans (hy.trans hUT)))).mul
      (spin_local D ((Nat.le_add_right _ _).trans (hz.trans hUT)))
  rw [signals_raw_triple _ _ _ _ _ hi]
  refine scale_prediction (hf.prediction ν R e hlocal
    (h.raw_triple hf.full he ht₀ hs.pos hxy hxz hyz hy hz hfar))
    (mul_nonneg (slope_pos ν hR).le (sq_nonneg _))
    ((h.normalized_raw q ht hs hT htU hscale).trans ?_)
  have hd := ht.width
  have hw := hs.width
  have hu := hT.width
  exact mul_le_mul_of_nonneg_right
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity)

end UniqueCFT.Lattice.Collision.Transfer
end
