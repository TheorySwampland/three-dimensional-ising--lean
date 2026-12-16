module

public import UniqueCFT.Conformal.Modular.Locality.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Euclidean observation of a local plane operator and a bounded
multiplication on another time slice. The two possible time orders
are represented by the same sample integral. -/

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

open UniqueCFT.Transfer (farAbove)

variable {o : ℂ} {r s h t : ℝ} {m : TemperedField → ℝ}
    (hm : RecordBound μ.toMeasure globalGerm m)
    {B : Planar.Space globalGerm μ.toMeasure →L[ℂ] Planar.Space globalGerm μ.toMeasure}
    {w : Lp ℂ 2 μ.toMeasure}

theorem future_far (o : ℂ) (hr : 0 < r) (hs : 7*r < s)
    {x : Lp ℂ 2 μ.toMeasure} (hx : x ∈ future μ) :
    sampleShift hμ s x ∈ lpMeas ℂ ℂ (localField (farAbove o r)) 2 μ.toMeasure := by
  have he : (fun u => u + timeShiftVec 2 s) '' positiveTime ⊆ farAbove o r := by
    rintro _ ⟨u, hu, rfl⟩
    change 0 < u 0 at hu
    have hb : 7*r < (u + timeShiftVec 2 s) 0 := by rw [Pi.add_apply,timeVec_zero]; linarith
    refine ⟨by linarith,le_trans ?_ (dist_le_pi_dist _ _ 0)⟩
    simpa [planeLift,Real.dist_eq] using hb.le.trans (le_abs_self _)
  have hp := tick_preserving hμ s
  have hg := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have hl := (measurable_shift_local (timeShiftVec 2 s) positiveTime).mono
    (localField_mono he) le_rfl
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨hg.mk x ∘ tick s,hg.stronglyMeasurable_mk.comp_measurable hl,
      (sample_ae hμ s x).trans (hp.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk)⟩

theorem shift_product_ae (x : space R) (s : ℝ) (ht : 0 ≤ t) :
    sampleShift hμ s (product hμ hR hm x ht).val =ᵐ[μ.toMeasure] fun ω =>
      (m (tick s ω) : ℂ) * (identification hμ hR x).val (tick (t+s) ω) := by
  refine (sample_ae hμ s _).trans
    (((tick_preserving hμ s).quasiMeasurePreserving.ae_eq_comp
      (product_ae hμ hR hm x ht)).trans ?_)
  exact .of_forall fun ω => by rw [Function.comp_apply,tick_add]

theorem mirror_product_ae (x : space R) (s : ℝ) (ht : 0 ≤ t) :
    (fun ω => sampleShift hμ s (product hμ hR hm x ht).val (timeMirror.sample ω))
      =ᵐ[μ.toMeasure] fun ω =>
        (m (tick (-s) ω) : ℂ) * (identification hμ hR x).val (tick (-(t+s)) ω) := by
  filter_upwards [(timeMirror.preserving hμ).quasiMeasurePreserving.ae_eq_comp
    (shift_product_ae hμ hR hm x s ht), reading_reflection hμ hR hm s,
    plane_tick_reflection hμ hR (identification hμ hR x).property (t+s)]
    with ω a b c
  simp only [Function.comp_apply] at a
  rw [a,b,c]

theorem mirror_receive_ae (x : space R) (s : ℝ) :
    (fun ω => receiving hμ hR s x (timeMirror.sample ω)) =ᵐ[μ.toMeasure]
      fun ω => (identification hμ hR x).val (tick (-s) ω) := by
  exact ((timeMirror.preserving hμ).quasiMeasurePreserving.ae_eq_comp
    (receive_ae hμ hR s x)).trans
    (plane_tick_reflection hμ hR (identification hμ hR x).property s)

def correlator (ξ η : space R) (w : Lp ℂ 2 μ.toMeasure)
    (m : TemperedField → ℝ) (h s : ℝ) : ℂ :=
  ∫ ω, conj ((identification hμ hR ξ).val (tick h ω)) * w ω *
    ((m (tick (-s) ω) : ℂ) * (identification hμ hR η).val (tick (-(h+s)) ω)) ∂μ.toMeasure

theorem insertion_pair (hb : Insertion (farAbove o r) B w)
    {F G : Lp ℂ 2 μ.toMeasure}
    (hF : F ∈ lpMeas ℂ ℂ (localField (farAbove o r)) 2 μ.toMeasure) (h₁ : bounded F)
    (hG : G ∈ lpMeas ℂ ℂ (localField (farAbove o r)) 2 μ.toMeasure) (h₂ : bounded G)
    {x y : space R} (hx : projectComplex μ F = identification hμ hR x)
    (hy : projectComplex μ G = identification hμ hR y) :
    Bilateral.pair timeMirror.sample F w G = ⟪x,onSpace hμ hR B y⟫_ℂ := by
  rw [← hb F hF h₁ G hG h₂,hx,hy,← onSpace_apply,
    LinearIsometryEquiv.inner_map_map]

variable (hb : Insertion (farAbove o r) B w) (hr : 0 < r)
    {ξ η : space R}
    (hξ : bounded (identification hμ hR ξ).val)
    (hη : bounded (identification hμ hR η).val)

include hb hr hξ hη

theorem positive_order (hh : 7*r < h) (hs : 7*r < s) :
    correlator hμ hR ξ η w m h s =
      ⟪(timeHeat R).T h ξ,onSpace hμ hR B
        ((timeHeat R).T s (onSpace hμ hR hm.op ((timeHeat R).T h η)))⟫_ℂ := by
  have ha : 0 ≤ h := by linarith
  have hc : 0 ≤ s := by linarith
  refine Eq.trans ?_ (insertion_pair hμ hR hb (receiving_far hμ o hR hr hh ξ)
    (shifted_bounded hμ h hξ) (future_far hμ o hr hs (product hμ hR hm η ha).property)
    (shifted_bounded hμ s (product_bounded hμ hR hm η ha hη))
    (project hμ hR ha ξ).symm (project_shift_product hμ hR hm η hc ha))
  apply integral_congr_ae
  filter_upwards [receive_ae hμ hR h ξ,mirror_product_ae hμ hR hm η s ha] with ω h₁ h₂
  rw [h₁,h₂]

theorem negative_order (hh : 7*r < h-s) (hs : 7*r < s) :
    correlator hμ hR ξ η w m h (-s) =
      ⟪(timeHeat R).T (h-s) ξ,onSpace hμ hR hm.op
        ((timeHeat R).T s (onSpace hμ hR B ((timeHeat R).T (h-s) η)))⟫_ℂ := by
  have ha : 0 ≤ h-s := by linarith
  have hc : 0 ≤ s := by linarith
  have he (u v : space R) : ⟪onSpace hμ hR hm.op u,v⟫_ℂ = ⟪u,onSpace hμ hR hm.op v⟫_ℂ := by
    rw [← (identification hμ hR).inner_map_map,← (identification hμ hR).inner_map_map u,
      onSpace_apply,onSpace_apply,← ContinuousLinearMap.adjoint_inner_right hm.op,
      ← ContinuousLinearMap.star_eq_adjoint,hm.selfAdjoint.star_eq]
  have hj (u v : space R) :
      ⟪(timeHeat R).T s u,v⟫_ℂ = ⟪u,(timeHeat R).T s v⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) hc u v
  have hi := insertion_pair hμ hR hb (future_far hμ o hr hs (product hμ hR hm ξ ha).property)
    (shifted_bounded hμ s (product_bounded hμ hR hm ξ ha hξ)) (receiving_far hμ o hR hr hh η)
    (shifted_bounded hμ (h-s) hη) (project_shift_product hμ hR hm ξ hc ha) (project hμ hR ha η).symm
  rw [hj,he] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards [shift_product_ae hμ hR hm ξ s ha,mirror_receive_ae hμ hR η (h-s)] with ω h₁ h₂
  rw [h₁,h₂,sub_add_cancel,neg_neg,← sub_eq_add_neg,map_mul,Complex.conj_ofReal]
  ring

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
