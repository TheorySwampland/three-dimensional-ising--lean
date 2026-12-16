module

public import UniqueCFT.Conformal.Modular.Locality.Sample
import Mathlib.Tactic.Ring

/-! A bounded reading on the plane can be applied to a future observable
before or after the transfer projection. Translating the product once more
therefore produces exactly two heat operators around the reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Entropy Entropy.Planar Entropy.Kosaki Coupling
open StripWindow.Interior StripWindow.Interior.Bilateral
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

variable {m : TemperedField → ℝ} (hm : RecordBound μ.toMeasure globalGerm m)
    {s t : ℝ}

local instance : Fact (localField positiveTime ≤ (inferInstance : MeasurableSpace TemperedField)) :=
  ⟨localField_le _⟩

include hμ in
theorem futureReading (hm : RecordBound μ.toMeasure globalGerm m) :
    RecordBound μ.toMeasure (localField positiveTime) m := by
  refine ⟨?_,hm.bound⟩
  obtain ⟨C,hC⟩ := hm.bound
  have hb : MemLp m 2 μ.toMeasure :=
    MemLp.of_bound (hm.measurable.mono (Fact.out : globalGerm ≤
      (inferInstance : MeasurableSpace TemperedField))) C (by simpa only [Real.norm_eq_abs] using hC)
  have hx : hb.toLp m ∈ lpMeas ℝ ℝ globalGerm 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hm.measurable.congr hb.coeFn_toLp.symm)
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp (plane_below hμ hx)).congr hb.coeFn_toLp

def product (hm : RecordBound μ.toMeasure globalGerm m)
    (x : GNS.space R) (ht : 0 ≤ t) : future μ :=
  (futureReading hμ hm).op ⟨receiving hμ hR t x,
    sampleShift_future hμ ht ((complex_lpMeas_le (plane_below hμ)) (identification hμ hR x).property)⟩

theorem product_ae (x : GNS.space R) (ht : 0 ≤ t) :
    (product hμ hR hm x ht).val =ᵐ[μ.toMeasure] fun ω =>
      (m ω : ℂ) * (identification hμ hR x).val (tick t ω) :=
  ((futureReading hμ hm).op_ae _).trans
    ((Filter.EventuallyEq.rfl (f := fun ω => (m ω : ℂ))).mul (receive_ae hμ hR t x))

theorem project_product (x : GNS.space R) (ht : 0 ≤ t) :
    projectComplex μ (product hμ hR hm x ht).val =
      hm.op (identification hμ hR ((timeHeat R).T t x)) := by
  rw [project hμ hR ht]
  apply ext_inner_left ℂ
  intro y
  rw [← ContinuousLinearMap.adjoint_inner_left hm.op, ← ContinuousLinearMap.star_eq_adjoint,
    hm.selfAdjoint.star_eq]
  unfold projectComplex
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [product_ae hμ hR hm x ht, hm.op_ae y, receive_ae hμ hR t x] with ω ha hb hc
  rw [ha,hb,hc,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem product_bounded (x : GNS.space R) (ht : 0 ≤ t)
    (hx : bounded (identification hμ hR x).val) :
    bounded (product hμ hR hm x ht).val := by
  obtain ⟨C,hC⟩ := hm.bound
  obtain ⟨D,hD⟩ := hx
  refine ⟨max C 0 * D,?_⟩
  filter_upwards [product_ae hμ hR hm x ht,hC,
    (tick_preserving hμ t).quasiMeasurePreserving.ae hD] with ω he hc hd
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hc.trans (le_max_left _ _)) hd (norm_nonneg _) (le_max_right _ _)

def onSpace (A : Planar.Space globalGerm μ.toMeasure →L[ℂ] Planar.Space globalGerm μ.toMeasure) :=
  (identification hμ hR).symm.conjStarAlgEquiv A

theorem onSpace_apply
    (A : Planar.Space globalGerm μ.toMeasure →L[ℂ] Planar.Space globalGerm μ.toMeasure)
    (x : GNS.space R) :
    identification hμ hR (onSpace hμ hR A x) = A (identification hμ hR x) :=
  (identification hμ hR).apply_symm_apply _

theorem project_shift (hs : 0 ≤ s) {z : Lp ℂ 2 μ.toMeasure} (hz : z ∈ future μ)
    {x : GNS.space R} (he : projectComplex μ z = identification hμ hR x) :
    projectComplex μ (sampleShift hμ s z) = identification hμ hR ((timeHeat R).T s x) := by
  rw [project hμ hR hs,receiving,← he]
  exact ((actualPlane hμ (actualPair hR) (partner_spec hR)).compress hμ hs hz).symm

theorem project_shift_product (x : GNS.space R) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    projectComplex μ (sampleShift hμ s (product hμ hR hm x ht).val) =
      identification hμ hR ((timeHeat R).T s (onSpace hμ hR hm.op ((timeHeat R).T t x))) := by
  apply project_shift hμ hR hs (product hμ hR hm x ht).property
  rw [onSpace_apply,project_product]

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
