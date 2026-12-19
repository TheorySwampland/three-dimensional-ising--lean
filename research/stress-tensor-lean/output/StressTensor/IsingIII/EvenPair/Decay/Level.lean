module

public import StressTensor.IsingIII.EvenPair.Decay.Isolated
public import StressTensor.IsingIII.EvenPair.Diagonal.Leg
public import StressTensor.IsingIII.EvenPair.Reflection
public import UniqueCFT.Conformal.Radial.EvenMean
import StressTensor.IsingIII.RealTime.Oscillation.Window
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Conformal.Radial.ProductPole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Normalized insertions at a single center. The eigenvector equation
at radial time one suffices for centering and boundedness, including
for the entire level at twice the magnetic dimension. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Decay

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

open UniqueCFT.Diamond.Domain.Magnetic
open RadialSpin.Odd (insertAt insert_inside)

section OneStep

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {d Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {u : Space μ} {F : Ambient μ}

theorem level_mean (hd : 0 < d) (hu : u ∈ level hs d) :
    (∫ ω, u.val ω ∂μ.toMeasure) = 0 := by
  have hx : S hs 1 u = Real.exp (-d) • u := Module.End.mem_eigenspace_iff.mp hu
  have he := mean_S hs 1 u
  rw [mean_vacuum, mean_vacuum, hx, sphere_smul_left] at he
  have hn := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  rw [mean_vacuum]
  exact (mul_eq_zero.mp (show (Real.exp (-d) - 1) * ⟪u, vacuum μ⟫ = 0 by
    rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hn.ne)

include hμ in
theorem level_bound (hu : u ∈ level hs d) : Bounded u.val := by
  have hx : S hs 1 u = Real.exp (-d) • u := Module.End.mem_eigenspace_iff.mp hu
  obtain ⟨C, _, h⟩ := S_bound hμ hs one_pos
  have hb : Essential (S hs 1 u) (C*‖u‖) := h u
  rw [hx] at hb
  exact ⟨_, Essential.unsmul (Real.exp_pos _) hb⟩

theorem placed_bound {C : ℝ} (hb : ∀ᵐ ω ∂μ.toMeasure, |F ω| ≤ C) (x : Point 2) (t : ℝ) :
    ∀ᵐ ω ∂μ.toMeasure, |place hμ hs x t F ω| ≤ C := by
  have hm : ∀ᵐ ω ∂μ.toMeasure, |move hs (-Real.log t) F ω| ≤ C := by
    filter_upwards [move_ae hs (-Real.log t) F,
      (sample_preserving hs (-Real.log t)).quasiMeasurePreserving.ae hb] with ω he hw
    rwa [he]
  filter_upwards [shift_ae hμ x (move hs (-Real.log t) F),
    (shift_preserving hμ x).quasiMeasurePreserving.ae hm] with ω he hw
  rw [place_apply, he]
  exact hw

theorem placed_mean (F : Ambient μ) (x : Point 2) (t : ℝ) :
    (∫ ω, place hμ hs x t F ω ∂μ.toMeasure) = ∫ ω, F ω ∂μ.toMeasure := by
  rw [place_apply, ← mean_move hs (-Real.log t) F]
  exact Signed.Lifted.integral ⟨(Lp.memLp _).aestronglyMeasurable, shift_ae hμ x _⟩
    (shift_preserving hμ x)

theorem base_bound (hu : u ∈ level hs d) :
    Bounded (insertAt hμ hs d u (-Diamond.time) (1/4)) := by
  obtain ⟨C, hc⟩ := level_bound hμ hs hu
  have hb : Bounded (place hμ hs (-Diamond.time) (1/4) u.val) :=
    ⟨C, placed_bound hμ hs hc _ _⟩
  exact hb.smul _

theorem base_mean (hd : 0 < d) (hu : u ∈ level hs d) :
    (∫ ω, insertAt hμ hs d u (-Diamond.time) (1/4) ω ∂μ.toMeasure) = 0 := by
  rw [Signed.integral_vector, insertAt, real_inner_smul_left, ← Signed.integral_vector,
    placed_mean, level_mean hs hd hu, mul_zero]

theorem base_local (u : Space μ) (d : ℝ) :
    insertAt hμ hs d u (-Diamond.time) (1/4) ∈ localSpace μ (Metric.ball 0 2) := by
  refine localSpace_mono μ ?_ (insert_inside hμ hs d u _ (by norm_num))
  intro v hv
  have h := norm_sub_norm_le v (-Diamond.time)
  rw [norm_neg, RealTime.Oscillation.time_unit] at h
  rw [Metric.mem_ball, dist_zero_right]
  linarith only [h, (norm_le_euclidean_radius _).trans_lt
    (show radius (v - -Diamond.time) < 1/4 from hv)]

theorem Centered.reflected {X : Plane.Place} {G : ℝ → Ambient μ}
    (hg : Centered μ (Plane.join 0 X) G) :
    Centered μ (Plane.join 0 X) (fun t => reflectLp hμ (axis 0) (G t)) := by
  have hp := (mirror (axis 0)).preserving hμ
  constructor
  · obtain ⟨C,hc,h⟩ := hg.bound
    refine ⟨C, hc, h.mono fun t ht => ?_⟩
    filter_upwards [reflectLp_ae hμ (axis 0) (G t), hp.quasiMeasurePreserving.ae ht] with ω he hw
    rw [he]
    exact hw
  · refine hg.mean.mono fun t ht => ?_
    exact (Signed.Lifted.integral
      ⟨(Lp.memLp (G t)).aestronglyMeasurable, reflectLp_ae hμ (axis 0) (G t)⟩ hp).trans ht
  · refine hg.support.mono fun t ht => ?_
    have he : (mirror (axis 0)).motion (Plane.join 0 X) = Plane.join 0 X := by
      funext i
      rw [mirror_axis]
      split
      · subst i
        rw [Plane.join_zero, neg_zero]
      · rfl
    have hl := (mirror (axis 0)).sample_local (Metric.ball (Plane.join 0 X) (2*t))
    have hr : (mirror (axis 0)).motion ⁻¹' Metric.ball (Plane.join 0 X) (2*t) =
        Metric.ball (Plane.join 0 X) (2*t) := by
      ext x
      rw [Set.mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm,
        ← RealTime.time_norm (x - _), mirror_sub, he]
    rw [hr] at hl
    exact pullback_local hp hl ht

end OneStep

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {d Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (hs : IsScaleCovariant (Probe.law μ p) Δ) {u : Space (Probe.law μ p)}

def front (d : ℝ) (u : Space (Probe.law μ p)) (X : Plane.Place) (t : ℝ) :
    Ambient (Probe.law μ p) :=
  t^d • shiftLp hμ ((-t) • Diamond.time) (leg hμ hs d u X (t/4))

theorem front_centered (hd : 0 < d) (hu : u ∈ level hs d) (X : Plane.Place) :
    Centered (Probe.law μ p) (Plane.join 0 X) (front hμ hs d u X) := by
  constructor
  · obtain ⟨C, hc⟩ := base_bound hμ hs hu
    refine ⟨|C|, abs_nonneg _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [front, leg_normalize hμ hs _ _ _ ht]
    exact (placed_bound hμ hs hc _ _).mono fun _ h => h.trans (le_abs_self _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [front, leg_normalize hμ hs _ _ _ ht, placed_mean, base_mean hμ hs hd hu]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [front, leg_normalize hμ hs _ _ _ ht]
    refine localSpace_mono _ ?_ (place_local hμ hs _ ht (base_local hμ hs _ _))
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, mul_comm]
    exact mul_lt_mul_of_pos_right (by simpa only [Metric.mem_ball, dist_zero_right] using hz) ht

theorem site_ne {X Y : Plane.Place} (hxy : X ≠ Y) : Plane.join 0 X ≠ Plane.join 0 Y := by
  intro h
  exact hxy (by simpa only [Plane.foot_join] using congrArg Plane.foot h)

#check @level_mean
#print axioms level_mean
#check @level_bound
#print axioms level_bound
#check @placed_bound
#print axioms placed_bound
#check @placed_mean
#print axioms placed_mean
#check @base_bound
#print axioms base_bound
#check @base_mean
#print axioms base_mean
#check @base_local
#print axioms base_local
#check @Centered.reflected
#print axioms Centered.reflected
#check @front
#print axioms front
#check @front_centered
#print axioms front_centered
#check @site_ne
#print axioms site_ne

end StressTensor.IsingIII.EvenPair.Decay
end
