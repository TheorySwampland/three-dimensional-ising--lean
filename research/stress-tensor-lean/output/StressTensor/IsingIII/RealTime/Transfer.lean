module

public import StressTensor.IsingIII.RealTime.Multiplier
public import StressTensor.IsingIII.RealTime.Unit.Plane
public import UniqueCFT.Conformal.Modular.Locality.Sample

/-! Conditional independence at a translated plane for arbitrary complex
L² readings. A receiving vector is a signed sample shift of the original
magnetic reconstruction, before taking any conditional expectation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki Wick.Locality
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

def above (s : ℝ) : Set (Point 2) := {q | s < q 0}
def below (s : ℝ) : Set (Point 2) := {q | q 0 < s}

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {η : FieldLaw}
    (hη : IsSubsequentialScalingLimit ν p a η)
    {U V : Set (Point 2)} {x y : Bulk η} {s t : ℝ}

theorem shifted_local (hx : x ∈ record η U)
    (h : ∀ q ∈ U, q + timeShiftVec 2 s ∈ V) :
    Wick.sampleShift hη s x ∈ record η V := by
  have hg := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have hl := (measurable_shift_local (timeShiftVec 2 s) U).mono
    (localField_mono (Set.image_subset_iff.mpr h)) le_rfl
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨hg.mk x ∘ tick s, hg.stronglyMeasurable_mk.comp_measurable hl,
      (sample_ae hη s x).trans ((tick_preserving hη s).quasiMeasurePreserving.ae_eq_comp
        hg.ae_eq_mk)⟩

theorem shift_add (s t : ℝ) (x : Bulk η) :
    Wick.sampleShift hη s (Wick.sampleShift hη t x) = Wick.sampleShift hη (s+t) x := by
  apply Lp.ext
  refine ((sample_ae hη s _).trans
    ((tick_preserving hη s).quasiMeasurePreserving.ae_eq_comp (sample_ae hη t x))).trans ?_
  refine EventuallyEq.trans ?_ (sample_ae hη (s+t) x).symm
  exact Eventually.of_forall fun ω => congrArg x ((tick_add t s ω).trans (by rw [add_comm t s]))

theorem shift_zero (x : Bulk η) : Wick.sampleShift hη 0 x = x := by
  apply Lp.ext
  refine (sample_ae hη 0 x).trans (Eventually.of_forall fun ω => ?_)
  have he : timeShiftVec 2 0 = 0 := by rw [← Wick.physical_time_vec, zero_smul]
  simp only [tick, he, Coupling.shift_zero]

theorem shift_above (hx : x ∈ record η (above t)) (s : ℝ) :
    Wick.sampleShift hη s x ∈ record η (above (t+s)) := by
  refine shifted_local hη hx ?_
  intro q hq
  change t + s < (q + timeShiftVec 2 s) 0
  rw [Pi.add_apply, Wick.timeVec_zero]
  exact add_lt_add_left (show t < q 0 from hq) _

theorem shift_below (hx : x ∈ record η (below t)) (s : ℝ) :
    Wick.sampleShift hη s x ∈ record η (below (t+s)) := by
  refine shifted_local hη hx ?_
  intro q hq
  change (q + timeShiftVec 2 s) 0 < t + s
  rw [Pi.add_apply, Wick.timeVec_zero]
  exact add_lt_add_left (show q 0 < t from hq) _

include hη in
theorem separate_zero (hx : x ∈ record η (below 0)) (hy : y ∈ record η (above 0)) :
    ⟪x, y⟫_ℂ = ⟪(Wick.plane η).orthogonalProjectionOnto x,
      (Wick.plane η).orthogonalProjectionOnto y⟫_ℂ := by
  have he (u v : Radial.Ambient η) (hu : u ∈ Radial.localSpace η (below 0))
      (hv : v ∈ Radial.localSpace η (above 0)) :
      ⟪complexVector u, complexVector v⟫_ℂ =
        ⟪(Wick.plane η).starProjection (complexVector u),
          (Wick.plane η).starProjection (complexVector v)⟫_ℂ := by
    unfold Wick.plane
    rw [complexVector_project, complexVector_project, complexVector_inner,
      complexVector_inner, real_inner_comm, Wick.separates hη v hv u hu, real_inner_comm]
  change _ = ⟪(Wick.plane η).starProjection x, (Wick.plane η).starProjection y⟫_ℂ
  rw [← complexVector_parts x, ← complexVector_parts y]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    he _ _ (realPart_mem hx) (realPart_mem hy), he _ _ (realPart_mem hx) (imagPart_mem hy),
    he _ _ (imagPart_mem hx) (realPart_mem hy), he _ _ (imagPart_mem hx) (imagPart_mem hy)]

theorem separate_at (hx : x ∈ record η (below s)) (hy : y ∈ record η (above s)) :
    ⟪x, y⟫_ℂ =
      ⟪(Wick.plane η).orthogonalProjectionOnto (Wick.sampleShift hη (-s) x),
        (Wick.plane η).orthogonalProjectionOnto (Wick.sampleShift hη (-s) y)⟫_ℂ := by
  have h₁ := shift_below hη hx (-s)
  have h₂ := shift_above hη hy (-s)
  rw [add_neg_cancel] at h₁ h₂
  exact ((Wick.sampleShift hη (-s)).inner_map_map x y).symm.trans (separate_zero hη h₁ h₂)

def reverse : Bulk η →ₗᵢ[ℂ] Bulk η :=
  Lp.compMeasurePreservingₗᵢ ℂ Wick.timeMirror.sample (Wick.timeMirror.preserving hη)

theorem reverse_ae (x : Bulk η) :
    reverse hη x =ᵐ[η.toMeasure] x ∘ Wick.timeMirror.sample :=
  Lp.coeFn_compMeasurePreserving x (Wick.timeMirror.preserving hη)

theorem reverse_twice (x : Bulk η) : reverse hη (reverse hη x) = x := by
  apply Lp.ext
  refine ((reverse_ae hη _).trans
    ((Wick.timeMirror.preserving hη).quasiMeasurePreserving.ae_eq_comp (reverse_ae hη x))).trans ?_
  exact Eventually.of_forall fun ω => congrArg x (Wick.timeMirror_involutive ω)

variable {S : WightmanFamily 2} (hS : IsWightmanReconstruction η S)

include hS in
theorem project_reverse (x : Bulk η) :
    (Wick.plane η).orthogonalProjectionOnto (reverse hη x) =
      (Wick.plane η).orthogonalProjectionOnto x := by
  apply ext_inner_left ℂ
  intro y
  have he : reverse hη y.val = y.val :=
    complex_reflection_fixed (Wick.timeMirror.preserving hη)
      (fun _ hz => Wick.fixed_on_plane hη (Wick.actualPair hS) (Wick.partner_spec hS) hz)
      y.property
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact (congrArg (fun z => ⟪z, reverse hη x⟫_ℂ) he.symm).trans
    ((reverse hη).inner_map_map _ _)

variable {μ : FieldLaw} {R : WightmanFamily 2} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem receive_above (s : ℝ) (x : GNS.space R) :
    M.receiveIso hμ s x ∈ record (Probe.law μ p) (above s) := by
  have he : (M.identification hμ x).val ∈ record (Probe.law μ p) (above 0) :=
    complex_lpMeas_le (Wick.plane_below hμ) (M.identification hμ x).property
  simpa only [zero_add, M.receiveIso_apply] using shift_above hμ he s

theorem receive_below (s : ℝ) (x : GNS.space R) :
    M.receiveIso hμ s x ∈ record (Probe.law μ p) (below s) := by
  have he : (M.identification hμ x).val ∈ record (Probe.law μ p) (below 0) :=
    complex_lpMeas_le (Wick.plane_below_negative hμ) (M.identification hμ x).property
  simpa only [zero_add, M.receiveIso_apply] using shift_below hμ he s

theorem shift_receive (t s : ℝ) (x : GNS.space R) :
    Wick.sampleShift hμ t (M.receiveIso hμ s x) = M.receiveIso hμ (t+s) x :=
  shift_add hμ t s _

theorem reverse_receive (s : ℝ) (x : GNS.space R) :
    reverse hμ (M.receiveIso hμ s x) = M.receiveIso hμ (-s) x := by
  apply Lp.ext
  rw [M.receiveIso_apply, M.receiveIso_apply]
  refine ((reverse_ae hμ _).trans
    ((Wick.timeMirror.preserving hμ).quasiMeasurePreserving.ae_eq_comp
      (sample_ae hμ s (M.identification hμ x).val))).trans ?_
  refine EventuallyEq.trans ?_ (sample_ae hμ (-s) _).symm
  exact plane_tick_reflection hμ M.reconstruction (M.identification hμ x).property s

theorem project_receive_neg (ht : 0 ≤ t) (x : GNS.space R) :
    (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto (M.receiveIso hμ (-t) x) =
      M.identification hμ ((timeHeat R).T t x) := by
  rw [← reverse_receive, project_reverse hμ M.reconstruction]
  exact (M.project hμ ht x).symm

end StressTensor.IsingIII.RealTime
end
