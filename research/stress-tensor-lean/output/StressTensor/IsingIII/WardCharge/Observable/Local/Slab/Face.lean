module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Congruence
import StressTensor.IsingIII.WardCharge.Surface.Boundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! The derivative of the Euclidean face at any unoccupied time.
A translated slab avoids a second differentiation under the integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology ContDiff SchwartzMap

variable {P : Set (Point 2)} {J : Flux.Current} {a t : ℝ} {η : 𝓢(Place, ℝ)}
open QFTModel.Ising3D

theorem Flux.regular.translate (hJ : Flux.regular P J) (b : Point 2) :
    Flux.regular ((fun u => b + u) ⁻¹' P) (fun u => J (b + u)) := by
  intro u hu
  obtain ⟨hs,hd⟩ := hJ (b+u) hu
  refine ⟨hs.comp u (contDiffAt_const.add contDiffAt_id),?_⟩
  unfold Flux.divField
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hd
  rw [fderiv_comp_add_left (f := fun x => J x i)]

namespace Slab

private theorem empty_slab (ha : 0 < a) (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, a < |p 0|) (hη : HasCompactSupport ⇑η)
    (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1) :
    face J η a - face J η (-a) = ∫ t in -a..a, side J η t := by
  have ho : IsOpen {p : Point 2 | |p 0| < a} :=
    isOpen_lt (continuous_apply _).abs continuous_const
  obtain ⟨χ,hχ,hsub,hχ₀⟩ := Surface.compact_plateau (K := {(0 : Point 2)})
    isCompact_singleton ho (Set.singleton_subset_iff.mpr (by simpa using ha))
  have h := charge_eq ha hJ (fun p hp h => ((hP p hp).not_ge h).elim)
    hη hη₀ hχ (hχ₀ 0 rfl) (fun _ hp => hsub hp)
  have hz := Flux.charge_zero hJ hχ (fun p hp =>
    notMem_tsupport_iff_eventuallyEq.mp fun hh => (hP p hp).not_ge (le_of_lt (hsub hh)))
  rw [hz,← neg_sub] at h
  exact neg_add_eq_zero.mp h.symm

private theorem translated_join (b t : ℝ) (y : Place) :
    Plane.join b 0 + Plane.join t y = Plane.join (b + t) y := by
  funext i
  cases i using Fin.cases <;> simp

theorem face_increment {s : ℝ} (hst : s < t) (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, p 0 ∉ Set.Icc s t) (hη : HasCompactSupport ⇑η)
    (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1) :
    face J η t - face J η s = ∫ u in s..t, side J η u := by
  let a := (t-s)/2
  let b := (t+s)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hst)
  have hp (p : Point 2) (h : Plane.join b 0 + p ∈ P) : a < |p 0| := by
    by_contra! hn
    obtain ⟨hl,hu⟩ := abs_le.mp hn
    apply hP _ h
    rw [Pi.add_apply,Plane.join_zero]
    unfold a at hl hu
    unfold b
    constructor <;> linarith only [hl,hu]
  have he := empty_slab ha (hJ.translate (Plane.join b 0)) hp hη hη₀
  have ht : b+a=t := by unfold b a; ring
  have hs : b+ -a=s := by unfold b a; ring
  have hside (u : ℝ) :
      side (fun p => J (Plane.join b 0 + p)) η u = side J η (b+u) := by
    simp only [side,translated_join]
  simp_rw [hside, intervalIntegral.integral_comp_add_left, face, translated_join, ht, hs] at he
  exact he

/-- Only an open interval containing the time in question is needed
for the fundamental theorem of calculus. -/
theorem face_hasDerivAt {l r : ℝ} (ht : t ∈ Set.Ioo l r) (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, p 0 ∉ Set.Ioo l r) (hη : HasCompactSupport ⇑η)
    (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hc : ContinuousOn (side J η) (Set.Ioo l r)) :
    HasDerivAt (face J η) (side J η t) t := by
  obtain ⟨s,hs,hst⟩ := exists_between ht.1
  have hsub : Set.uIcc s t ⊆ Set.Ioo l r := by
    rw [Set.uIcc_of_le hst.le]
    exact Set.Icc_subset_Ioo hs ht.2
  have h := intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (h.add_const (face J η s)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hst ht.2] with u hu
  have he := face_increment hu.1 hJ
    (fun p hp h => hP p hp (Set.Icc_subset_Ioo hs hu.2 h)) hη hη₀
  exact (sub_eq_iff_eq_add.mp he)

end Slab
end StressTensor.IsingIII.WardCharge.Observable.Local
end
