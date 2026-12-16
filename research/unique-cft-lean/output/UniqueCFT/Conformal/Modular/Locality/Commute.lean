module

public import UniqueCFT.Conformal.Modular.Locality.Displacement
public import UniqueCFT.Conformal.Modular.Locality.Direct
public import UniqueCFT.Conformal.Transfer.Bilateral.Complex
public import UniqueCFT.Conformal.Transfer.TimeCommute
public import UniqueCFT.Conformal.Spectrum.Rotation
import Mathlib.Tactic.Linarith

/-! A bounded germ insertion commutes with every spacelike translated
reading on a separated disk. There is no energy restriction on the
vectors in the resulting operator identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Entropy Entropy.Planar Entropy.Kosaki Coupling
open StripWindow.Interior
open StripWindow.Interior.Bilateral (Insertion bounded)
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

open UniqueCFT.Transfer (proxyBall farAbove)
open Metric

variable {o b : ℂ} {r t : ℝ}
    {B : Planar.Space globalGerm μ.toMeasure →L[ℂ] Planar.Space globalGerm μ.toMeasure}
    {m : TemperedField → ℝ} {w : Lp ℂ 2 μ.toMeasure}

theorem commutes_of_insertion (e : Circle) (hr : 0 < r)
    (hd : |t| < rightEdge e b r - leftEdge e o r)
    (hw : w ∈ lpMeas ℂ ℂ (localField (proxyBall o r)) 2 μ.toMeasure)
    (hb : Insertion (farAbove o r) B w)
    (hm : RecordBound μ.toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm (ball b r)] m μ.toMeasure) :
    Commute (onSpace hμ hR B) ((timeGroup R Diamond.time).U t * onSpace hμ hR hm.op *
      (timeGroup R Diamond.time).U (-t)) := by
  have hh : 0 < 21*r := by linarith
  have hc : 0 < 7*r := by linarith
  refine commute_of_thermal (h := 21*r) _ _
    (dense_halfHeated_set hμ hR (-e) (-(leftEdge e o r - r)) hh)
    (dense_halfHeated_set hμ hR e (rightEdge e b r + r) hh)
    ((abs_nonneg t).trans_lt hd) hc (by linarith) ?_ t hd
  rintro x ⟨ξ,hξ,hξ',rfl⟩ y ⟨η,hη,hη',rfl⟩
  obtain ⟨F,hF,hg⟩ := horizontal_correlator hμ hR e (ξ := ξ) (η := η) o b hr
    ((abs_nonneg t).trans_lt hd) hξ hξ' hη hw hm hl (21*r)
  refine ⟨ξ,η,rfl,rfl,F,hF,?_,?_⟩
  · intro s hs _
    exact (hg s).trans (positive_order hμ hR hm hb hr (ξ := ξ) (η := η) hξ' hη' (by linarith) hs)
  · intro s hs hs'
    exact (hg (-s)).trans (negative_order hμ hR hm hb hr (ξ := ξ) (η := η) hξ' hη' (by linarith) hs)

theorem commutes_reading (D : Records μ) (hr : 0 < r) (hd : |t| + 15*r < dist b o)
    (hB : B ∈ D.net (ball o r))
    {M : Planar.Space globalGerm μ.toMeasure →L[ℂ] Planar.Space globalGerm μ.toMeasure}
    (hM : M ∈ readings globalGerm (localGerm (ball b r)) μ.toMeasure) :
    Commute (onSpace hμ hR B) ((timeGroup R Diamond.time).U t * onSpace hμ hR M *
      (timeGroup R Diamond.time).U (-t)) := by
  have hn : b ≠ o := dist_pos.mp ((by linarith [abs_nonneg t] : 0 < |t| + 15*r).trans hd)
  obtain ⟨e,he⟩ := SpatialRotation.align b o hn
  change height e b - height e o = dist b o at he
  have hv : |t| < rightEdge e b r - leftEdge e o r := by
    unfold rightEdge leftEdge
    linarith only [he,hd]
  obtain ⟨_,_,H⟩ := exists_bilateral_proxy ν
  obtain ⟨w,hw,_,hb⟩ := H hμ D o hr B hB
  obtain ⟨m,hm,hl,rfl⟩ := hM
  exact commutes_of_insertion hμ hR e hr hv hw hb hm hl

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
