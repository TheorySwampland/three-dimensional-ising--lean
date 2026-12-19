module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector
public import StressTensor.IsingIII.RealTime.Tube.Geometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.RToEForwardTube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Real translations and the strong boundary of the vacuum distribution -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open OSReconstruction
open UniqueCFT.Diamond.Domain
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint timeAxis ray imagPart imagPart_ray)
open scoped SchwartzMap

variable {R : WightmanFamily 2}

/-- One component applied to the vacuum, as a vector distribution. -/
abbrev VacuumMap (R : WightmanFamily 2) := 𝓢(Point 2, ℂ) →L[ℂ] GNS.space R

namespace VacuumMap

abbrev cone := ForwardConeFlat 2 1

theorem cone_pos : IsCone cone := fun y hy r hr => forwardConeFlat_isCone 2 1 r hr y hy

theorem time_mem : Diamond.time ∈ cone := by
  refine ⟨fun _ => Diamond.time, ?_, ?_⟩
  · intro k
    fin_cases k
    norm_num [InOpenForwardCone, MinkowskiSpace.minkowskiNormSq_eq,
      MinkowskiSpace.timeComponent, MinkowskiSpace.spatialComponents, Diamond.time, Fin.sum_univ_two]
  ext j
  fin_cases j <;> rfl

theorem axis_mem {z : ℂ} (hz : 0 < z.im) : timeAxis z ∈ SCV.TubeDomain cone := by
  change imagPart (ray Diamond.time z) ∈ cone
  rw [imagPart_ray]
  exact cone_pos _ time_mem _ hz

theorem translate_mem {z : PointC} (hz : z ∈ SCV.TubeDomain cone) (x : Point 2) :
    realPoint x + z ∈ SCV.TubeDomain cone := by
  change imagPart (realPoint x + z) ∈ cone
  rw [RealTime.Tube.imagPart_add, RealTime.Tube.imagPart_real, zero_add]
  exact hz

variable (T : VacuumMap R)

/-- The spectral and translation assumptions concern the vacuum vector
distribution only. -/
def Spectral : Prop :=
  ∀ u : GNS.space R, HasFourierSupportInDualCone cone
    ((innerSL ℂ u).comp (T.comp physicsFourierFlatInvCLM))

def Covariant : Prop :=
  ∀ (a : Point 2) (f : 𝓢(Point 2, ℂ)),
    T (SchwartzMap.compSubConstCLM ℂ a f) = GNS.translation R a (T f)

def wave (z : PointC) : GNS.space R :=
  OPE.Buffered.Tube.value cone (forwardConeFlat_isOpen 2 1) (forwardConeFlat_convex 2 1)
    cone_pos (rToEForwardConeFlat_salient (d := 2) 1) (T.comp physicsFourierFlatInvCLM) z

def damped (s : ℝ) : GNS.space R := T.wave (timeAxis (vertical s))

theorem wave_continuous : ContinuousOn T.wave (SCV.TubeDomain cone) :=
  OPE.Buffered.Tube.value_continuousOn _ _ _ _ _ _

private def kernel (z : PointC) : 𝓢(Point 2, ℂ) :=
  multiDimPsiZExt cone (forwardConeFlat_isOpen 2 1) (forwardConeFlat_convex 2 1)
    cone_pos (rToEForwardConeFlat_salient (d := 2) 1) z

private theorem kernel_apply {z : PointC} (hz : z ∈ SCV.TubeDomain cone)
    {ξ : Point 2} (hξ : ξ ∈ DualConeFlat cone) :
    kernel z ξ = Complex.exp (Complex.I * ∑ i, z i * (ξ i : ℂ)) :=
  multiDimPsiZExt_apply_of_mem_dualCone _ _ _ _ _ _ hz hξ

private theorem kernel_translate {z : PointC} (hz : z ∈ SCV.TubeDomain cone) (x : Point 2)
    (ξ : Point 2) (hξ : ξ ∈ DualConeFlat cone) :
    kernel (realPoint x + z) ξ =
      physicsFourierFlatCLM (SCV.translateSchwartz (-x) (physicsFourierFlatInvCLM (kernel z))) ξ := by
  rw [section43_physicsFourierFlatCLM_translateSchwartz_apply, physicsFourierFlatCLM_inv_right,
    kernel_apply (translate_mem hz x) hξ, kernel_apply hz hξ, ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [Pi.add_apply, realPoint, Pi.neg_apply, Complex.ofReal_neg, neg_mul,
    Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib, mul_add, mul_neg, neg_neg]

/-- Translation of the damped point is ordinary physical translation.
Only values on the spectral cone enter this identity. -/
theorem wave_translate (hT : T.Spectral) (ht : T.Covariant)
    {z : PointC} (hz : z ∈ SCV.TubeDomain cone) (x : Point 2) :
    T.wave (realPoint x + z) = GNS.translation R x (T.wave z) := by
  let f := physicsFourierFlatInvCLM (kernel z)
  have he : T.wave (realPoint x + z) =
      (T.comp physicsFourierFlatInvCLM) (physicsFourierFlatCLM (SCV.translateSchwartz (-x) f)) :=
    ext_inner_left ℂ fun u => hasFourierSupportIn_eqOn (hT u) (kernel_translate hz x)
  have hshift : SCV.translateSchwartz (-x) f = SchwartzMap.compSubConstCLM ℂ x f := by
    ext y
    rw [SCV.translateSchwartz_apply, SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
  rw [he, ContinuousLinearMap.comp_apply, physicsFourierFlatInvCLM_left, hshift, ht]
  rfl

theorem wave_slice (hT : T.Spectral) (ht : T.Covariant) {s : ℝ} (hs : 0 < s) (x : Point 2) :
    T.wave (fun i => (x i : ℂ) + (s : ℂ) * (Diamond.time i : ℂ) * Complex.I) =
      GNS.translation R x (T.damped s) := by
  have e : (fun i => (x i : ℂ) + (s : ℂ) * (Diamond.time i : ℂ) * Complex.I) =
      realPoint x + timeAxis (vertical s) := by
    funext i
    simp only [realPoint, timeAxis, ray, vertical, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact T.wave_translate hT ht (axis_mem (by simpa [vertical] using hs)) x

theorem time_translate (hT : T.Spectral) (ht : T.Covariant) (t s : ℝ) (hs : 0 < s) :
    T.wave (timeAxis ((t : ℂ) + vertical s)) =
      (GNS.timeGroup R Diamond.time).U t (T.damped s) := by
  have e : timeAxis ((t : ℂ) + vertical s) =
      realPoint (t • Diamond.time) + timeAxis (vertical s) := by
    funext i
    simp only [timeAxis, ray, realPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, add_mul]
  rw [e, GNS.timeGroup_apply]
  exact T.wave_translate hT ht (axis_mem (by simpa [vertical] using hs)) _

theorem boundary (hT : T.Spectral) (ht : T.Covariant) (f : 𝓢(Point 2, ℂ))
    (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun s : ℝ => ∫ x, f x • GNS.translation R x (T.damped s))
      (𝓝[>] 0) (𝓝 (T f)) := by
  have he := OPE.Buffered.Tube.value_boundary cone (forwardConeFlat_isOpen 2 1)
    (forwardConeFlat_convex 2 1) cone_pos (rToEForwardConeFlat_salient (d := 2) 1)
    (T.comp physicsFourierFlatInvCLM) hT Diamond.time time_mem f hf
  rw [ContinuousLinearMap.comp_apply, physicsFourierFlatInvCLM_left] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact integral_congr_ae (.of_forall fun x => congrArg (fun v => f x • v) (T.wave_slice hT ht hs x))

end VacuumMap

end StressTensor.IsingIII.FieldIdentity
