module

public import StressTensor.Probe.Law
public import UniqueCFT.Field.Spectrum.Gram
public import UniqueCFT.Conformal.Spectrum.Physical
import IsingI.Rescale

/-! The variance-normalized realization of a fixed magnetic witness.
Multiplying each word by its exact degree factor preserves the Gram matrix.
The resulting unitary intertwines all real translations and their
continuations in every future direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Unit

open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint (probeScale)
open scoped InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest}

/-- A change of magnetic units, specified before any shell radii or mesh. -/
structure Model (μ : FieldLaw) (R : WightmanFamily 2) (p : NormalizationTest) where
  S : WightmanFamily 2
  reconstruction : IsWightmanReconstruction (Probe.law μ p) S
  positive : 0 < probeScale μ p
  distribution : ∀ n f, S.W n f = ((probeScale μ p : ℂ)⁻¹)^n * R.W n f

theorem exists_model (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) :
    Nonempty (Model μ R p) := by
  have hp := Probe.probeScale_pos h p
  obtain ⟨S, hS, hw⟩ := IsingI.reconstruction_scale h.2.1.reconstruction (inv_pos.mpr hp)
  exact ⟨⟨S, hS, hp, fun n f => by rw [hw, Complex.ofReal_inv]⟩⟩

def model (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) : Model μ R p :=
  Classical.choice (exists_model h p)

namespace Model

variable (M : Model μ R p)

theorem nonzero (M : Model μ R p) : (probeScale μ p : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr M.positive.ne'

theorem gram : Wick.SameGram (GNS.vector R)
    (fun u => (probeScale μ p : ℂ)^u.length • GNS.vector M.S u) := by
  intro u v
  rw [inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal,
    GNS.inner_vector, GNS.inner_vector, GNS.moment, GNS.moment, M.distribution,
    ← mul_assoc, ← pow_add, ← show (u.reverse ++ v).length = u.length + v.length by simp,
    inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ M.nonzero)]

/-- The original Hilbert space and the variance realization are unitarily
equivalent, including all null relations between different word lengths. -/
def J : GNS.space R ≃ₗᵢ[ℂ] GNS.space M.S :=
  LinearIsometryEquiv.ofSurjective (M.gram.isometry (Wick.total_words R)) (by
    apply (Wick.total_words M.S).surjective
    intro u
    refine ⟨((probeScale μ p : ℂ)^u.length)⁻¹ • GNS.vector R u, ?_⟩
    rw [map_smul, Wick.SameGram.isometry_apply, inv_smul_smul₀ (pow_ne_zero _ M.nonzero)])

theorem word (u : List RealTest) :
    M.J (GNS.vector R u) = (probeScale μ p : ℂ)^u.length • GNS.vector M.S u :=
  M.gram.isometry_apply (Wick.total_words R) u

theorem word_symm (u : List RealTest) :
    M.J.symm (GNS.vector M.S u) = ((probeScale μ p : ℂ)⁻¹)^u.length • GNS.vector R u := by
  apply M.J.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, M.word, inv_pow,
    inv_smul_smul₀ (pow_ne_zero _ M.nonzero)]

theorem vacuum : M.J (GNS.vacuum R) = GNS.vacuum M.S := by
  simpa only [GNS.vacuum, List.length_nil, pow_zero, one_smul] using M.word []

theorem translation (a : Point 2) (x : GNS.space R) :
    M.J (GNS.translation R a x) = GNS.translation M.S a (M.J x) := by
  refine (Wick.total_words R).induction (P := fun y =>
    M.J (GNS.translation R a y) = GNS.translation M.S a (M.J y))
    (isClosed_eq (M.J.continuous.comp (GNS.translation R a).continuous)
      ((GNS.translation M.S a).continuous.comp M.J.continuous)) (fun u => ?_) ?_ ?_ ?_ x
  · rw [GNS.translation_vector, M.word, M.word, map_smul, GNS.translation_vector,
      List.length_map]
  · simp only [map_zero]
  · intro y w hy hw
    simp only [map_add, hy, hw]
  · intro c y hy
    simp only [map_smul, hy]

theorem time (t : ℝ) (x : GNS.space R) :
    M.J ((GNS.timeGroup R Diamond.time).U t x) =
      (GNS.timeGroup M.S Diamond.time).U t (M.J x) :=
  M.translation (t • Diamond.time) x

theorem axis {e : Point 2} (he : e ∈ Minkowski.closedFutureCone 2)
    {w : ℂ} (hw : 0 ≤ w.im) (x : GNS.space R) :
    M.J (continuation (positiveSpectrum R e he) w x) =
      continuation (positiveSpectrum M.S e he) w (M.J x) := by
  have hu := upper (positiveSpectrum R e he) x
  have hv : Diamond.Domain.UpperBound
      (fun z => M.J (continuation (positiveSpectrum R e he) z x)) ‖x‖ :=
    ⟨M.J.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn
      hu.hol, M.J.continuous.comp_continuousOn hu.cont,
      fun z hz => (M.J.norm_map _).le.trans (hu.bound z hz)⟩
  refine hv.unique (upper (positiveSpectrum M.S e he) (M.J x)) (fun t => ?_) hw
  rw [continuation_real, continuation_real, GNS.timeGroup_apply, GNS.timeGroup_apply,
    M.translation]

theorem heat {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    M.J ((timeHeat R).T t x) = (timeHeat M.S).T t (M.J x) :=
  M.axis time_future (w := Diamond.Domain.vertical t) (by simpa using ht) x

end Model
end StressTensor.IsingIII.RealTime.Unit
end
