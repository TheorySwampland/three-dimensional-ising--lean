module

public import StressTensor.IsingIII.RealTime.Pinch.Average
public import StressTensor.IsingIII.RealTime.Integral
import UniqueCFT.Conformal.Domain.Conjugate

/-! Heat compression of one field as a vector integral. Only the
strong continuity of the compression and its uniform bound are used.
The radius, center and input vector may all vary along one filter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Pinch

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2} {s t K : ℝ}
    {P : PointMatrix R} {A : Place → GNS.space R →L[ℂ] GNS.space R}

def orbit (A : Place → GNS.space R →L[ℂ] GNS.space R) (z : Point 2 × GNS.space R) :=
  (evolution R).U (z.1 0) (A (foot z.1) ((evolution R).U (-(z.1 0)) z.2))

theorem orbit_zero (A : Place → GNS.space R →L[ℂ] GNS.space R) (y : Place) (ξ : GNS.space R) :
    orbit A (join 0 y, ξ) = A y ξ := by
  simp only [orbit, join_zero, foot_join, neg_zero, (evolution R).zero, one_apply_eq_self]

theorem orbit_continuous (ha : ∀ ξ, Continuous (fun y => A y ξ)) (hb : ∀ y, ‖A y‖ ≤ K) :
    Continuous (orbit A) := by
  have hu : Continuous (fun z : Point 2 × GNS.space R => z.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hv := (Diamond.Domain.orbit_joint (evolution R)).comp (hu.neg.prodMk continuous_snd)
  have hw := (Oscillation.strong_apply A ha hb).comp
    ((Diamond.Domain.Magnetic.Plane.continuous_foot.comp continuous_fst).prodMk hv)
  have hx := (Diamond.Domain.orbit_joint (evolution R)).comp (hu.prodMk hw)
  unfold orbit
  simpa only [Function.comp_def, Pi.neg_apply] using hx

theorem orbit_bound (hb : ∀ y, ‖A y‖ ≤ K) (q : Point 2) (ξ : GNS.space R) :
    ‖orbit A (q, ξ)‖ ≤ K * ‖ξ‖ := by
  rw [orbit, norm_group]
  exact ((A (foot q)).le_of_opNorm_le (hb _) _).trans_eq (by rw [norm_group])

variable (hs : 0 < s) (ht : 0 < t) (he : P.Compression s t A)
    (ha : ∀ ξ, Continuous (fun y => A y ξ)) (hb : ∀ y, ‖A y‖ ≤ K)

include he ha hb

theorem sandwich_integral {ε : ℝ} (hε : 0 < ε) (y : Place) (ξ : GNS.space R) :
    sandwich P (window ε y) hs ht ξ =
      ∫ q, Bump.centered ε (join 0 y) q • orbit A (q, ξ) := by
  have hi : Integrable (fun q => Bump.centered ε (join 0 y) q • orbit A (q, ξ)) :=
    average_integrable hε _ ((orbit_continuous ha hb).comp
      (continuous_id.prodMk (continuous_const (y := ξ))))
  refine ext_inner_left ℂ fun η => ?_
  have hη : Smooth R ((timeHeat R).T s η) := smooth_heat (spectrum R) hs η
  have hξ : Smooth R ((timeHeat R).T t ξ) := smooth_heat (spectrum R) ht ξ
  rw [sandwich, ContinuousLinearMap.comp_apply, Transverse.E_inner hs.le,
    PointMatrix.heated_apply, P.field_spacetime _ hη hξ, ← integral_inner hi]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [P.wave_heat hs ht A he, window_apply, ← Complex.coe_smul, inner_smul_right,
    orbit, Band.time_inner]

theorem sandwich_bound {ε : ℝ} (hε : 0 < ε) (y : Place) :
    ‖sandwich P (window ε y) hs ht‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hb y))
  intro ξ
  have hw := Bump.centered_unit hε (join 0 y)
  have hi := (Bump.centered ε (join 0 y)).continuous.integrable_of_hasCompactSupport
    (μ := volume) hw.hasCompactSupport
  rw [sandwich_integral hs ht he ha hb hε]
  refine (norm_integral_le_of_norm_le (hi.mul_const (K * ‖ξ‖))
    (Eventually.of_forall fun q => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (hw.nonneg q)]
    exact mul_le_mul_of_nonneg_left (orbit_bound hb q ξ) (hw.nonneg q)
  · rw [integral_mul_const, hw.mass, one_mul]

theorem moving_tendsto {ι : Type*} {l : Filter ι} {r : ι → ℝ} {c : ι → Place}
    {u : ι → GNS.space R} {y : Place} {ξ : GNS.space R}
    (hr : Tendsto r l (𝓝[>] 0)) (hc : Tendsto c l (𝓝 y)) (hu : Tendsto u l (𝓝 ξ)) :
    Tendsto (fun i => sandwich P (window (r i) (c i)) hs ht (u i)) l (𝓝 (A y ξ)) := by
  have hj : Continuous (join 0) :=
    Diamond.Domain.Magnetic.Plane.continuous_join.comp (continuous_const.prodMk continuous_id)
  have hz := average_tendsto hr ((hj.tendsto y).comp hc) hu (orbit_continuous ha hb)
  rw [orbit_zero] at hz
  refine hz.congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  exact (sandwich_integral hs ht he ha hb hi (c i) (u i)).symm

theorem sandwich_tendsto (y : Place) {u : ℝ → GNS.space R} {ξ : GNS.space R}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 ξ)) :
    Tendsto (fun ε => sandwich P (window ε y) hs ht (u ε)) (𝓝[>] 0) (𝓝 (A y ξ)) :=
  moving_tendsto hs ht he ha hb tendsto_id tendsto_const_nhds hu

theorem sandwich_strong (y : Place) (ξ : GNS.space R) :
    Tendsto (fun ε => sandwich P (window ε y) hs ht ξ) (𝓝[>] 0) (𝓝 (A y ξ)) :=
  sandwich_tendsto hs ht he ha hb y tendsto_const_nhds

end StressTensor.IsingIII.RealTime.Pinch
end
