module

public import StressTensor.IsingIII.RealTime.Unit.Main
public import UniqueCFT.Field.Parity
import UniqueCFT.Limit.Unit
import IsingI.Rescale
import IsingI.Uniqueness

/-! Spin reversal in the original magnetic GNS space. Moment uniqueness
on the Euclidean side and Wick uniqueness give the sign rule on all
Wightman distributions, including tests meeting the diagonals. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Parity

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)

include h in
theorem invariant : SpinFlipInvariant μ := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha : IsVanishingMesh a := ⟨hp, hz⟩
  exact spin_flip_of_weak_limit (ν := ν) ⟨a, z, ha, weak_limit_along_mesh h.1.1 ha⟩

include h in
theorem wightman (n : ℕ) (φ : Test 2 n) : (-1 : ℂ) ^ n * R.W n φ = R.W n φ := by
  obtain ⟨_, E, hE, hw, _, hu, _⟩ := h.2.1.reconstruction
  obtain ⟨M, hm, _, he, _⟩ := hE
  have hM : RepresentsFieldMoments μ (fun k => (-1 : ℂ) ^ k • M k) := by
    intro k f
    obtain ⟨hi, g, hg, hv⟩ := hm k f
    refine ⟨hi, g, hg, ?_⟩
    change (-1 : ℂ) ^ k * M k g = _
    rw [hv]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, one_mul]
    · rw [(invariant h).odd_moment hk, Complex.ofReal_zero, mul_zero]
  have hs : (fun k g => (-1 : ℂ) ^ k * E.S k g) = E.S := by
    funext k g
    rw [he k g]
    exact DFunLike.congr_fun (congrFun (IsingI.momentDistribution_unique hM hm) k) _
  have hw' := IsingI.wickPair_scale hw (-1)
  rw [show ((-1 : ℝ) : ℂ) = -1 by simp, hs] at hw'
  exact congrFun (congrFun (hu _ hw') n) φ

include h in
theorem gram : Wick.SameGram (GNS.vector R)
    (fun w => (-1 : ℂ) ^ w.length • GNS.vector R w) := by
  intro u v
  rw [inner_smul_left, inner_smul_right, map_pow, map_neg, map_one,
    GNS.inner_vector, ← mul_assoc, ← pow_add,
    ← show (u.reverse ++ v).length = u.length + v.length by simp]
  exact wightman h _ _

/-- Spin reversal acts in the given Wightman family without any
change of normalization or field law. -/
def flip : GNS.space R ≃ₗᵢ[ℂ] GNS.space R :=
  LinearIsometryEquiv.ofSurjective ((gram h).isometry (Wick.total_words R)) (by
    apply (Wick.total_words R).surjective
    intro w
    refine ⟨((-1 : ℂ) ^ w.length)⁻¹ • GNS.vector R w, ?_⟩
    rw [map_smul, Wick.SameGram.isometry_apply, inv_smul_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))])

theorem flip_vector (w : List RealTest) :
    flip h (GNS.vector R w) = (-1 : ℂ) ^ w.length • GNS.vector R w :=
  (gram h).isometry_apply (Wick.total_words R) w

theorem flip_vacuum : flip h (GNS.vacuum R) = GNS.vacuum R := by
  simpa only [GNS.vacuum, List.length_nil, pow_zero, one_smul] using flip_vector h []

theorem flip_twice (x : GNS.space R) : flip h (flip h x) = x := by
  refine (Wick.total_words R).induction (P := fun y => flip h (flip h y) = y)
    (isClosed_eq ((flip h).continuous.comp (flip h).continuous) continuous_id)
    (fun w => ?_) ?_ ?_ ?_ x
  · rw [flip_vector, map_smul, flip_vector, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul]
  · simp only [map_zero]
  · intro y w hy hw
    simp only [map_add, hy, hw]
  · intro c y hy
    simp only [map_smul, hy]

theorem flip_translation (a : Point 2) (x : GNS.space R) :
    flip h (GNS.translation R a x) = GNS.translation R a (flip h x) := by
  refine (Wick.total_words R).induction (P := fun y =>
    flip h (GNS.translation R a y) = GNS.translation R a (flip h y))
    (isClosed_eq ((flip h).continuous.comp (GNS.translation R a).continuous)
      ((GNS.translation R a).continuous.comp (flip h).continuous)) (fun w => ?_) ?_ ?_ ?_ x
  · rw [GNS.translation_vector, flip_vector, flip_vector, map_smul, GNS.translation_vector,
      List.length_map]
  · simp only [map_zero]
  · intro y w hy hw
    simp only [map_add, hy, hw]
  · intro c y hy
    simp only [map_smul, hy]

theorem flip_axis {e : Point 2} (he : e ∈ Minkowski.closedFutureCone 2)
    {w : ℂ} (hw : 0 ≤ w.im) (x : GNS.space R) :
    flip h (continuation (positiveSpectrum R e he) w x) =
      continuation (positiveSpectrum R e he) w (flip h x) := by
  have hu := upper (positiveSpectrum R e he) x
  have hv : Diamond.Domain.UpperBound
      (fun z => flip h (continuation (positiveSpectrum R e he) z x)) ‖x‖ :=
    ⟨(flip h).toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn
      hu.hol, (flip h).continuous.comp_continuousOn hu.cont,
      fun z hz => ((flip h).norm_map _).le.trans (hu.bound z hz)⟩
  refine hv.unique (upper (positiveSpectrum R e he) (flip h x)) (fun t => ?_) hw
  rw [continuation_real, continuation_real, GNS.timeGroup_apply, GNS.timeGroup_apply, flip_translation]

theorem flip_heat {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    flip h ((timeHeat R).T t x) = (timeHeat R).T t (flip h x) :=
  flip_axis h time_future (w := Diamond.Domain.vertical t) (by simpa using ht) x

end StressTensor.IsingIII.Generation.Parity
end
