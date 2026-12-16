module

public import UniqueCFT.Lattice.Report.Null.Region
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The finite-region resampling formula represents conditional
expectation of any bounded measurable reading. The input may depend
on all exterior coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Instrument Filter QFTModel.Ising3D
open scoped Classical

variable {I A : Type} [DecidableEq I] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] {Q : I → (I → A) → Law A} {K : I → Instrument A}
  {ν : ProbabilityMeasure SpinConfiguration} {f : (I → A) → ℝ} {S : Finset I}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_overwrite (S : Finset I) (z : ↥S → A) :
    Measurable[cylinderEvents {i | i ∉ S}] (fun x : I → A => overwrite S x z) := by
  let _ : MeasurableSpace (I → A) := cylinderEvents {i | i ∉ S}
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ S
  · simp only [overwrite,dite_eq_left hi]
    exact measurable_const
  simp only [overwrite,dite_eq_right hi]
  exact measurable_cylinderEvent_apply hi

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem partition (S : Finset I) (f : (I → A) → ℝ) :
    (∑ z : ↥S → A, (atom S z).indicator (fun _ => (1:ℝ)) *
      (fun x => f (overwrite S x z))) = f := by
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single (S.restrict x)]
  · have he : overwrite S x (S.restrict x) = x := by
      funext i
      by_cases hi : i ∈ S <;> simp [overwrite,hi]
    rw [Pi.mul_apply,Set.indicator_of_mem (show x ∈ atom S (S.restrict x) from rfl),
      one_mul,he]
  · intro z _ hz
    rw [Pi.mul_apply,Set.indicator_of_notMem (show x ∉ atom S z from fun h => hz h.symm),
      zero_mul]
  simp

theorem resample_eq_condExp (h : KernelLimit K ν Q) (a : A) (E : Outside S)
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    resample Q a S f =ᵐ[table K ν] (table K ν)[f | cylinderEvents {i | i ∉ S}] := by
  let M := table K ν
  let F := cylinderEvents (X := fun _ : I => A) {i | i ∉ S}
  let u (z : ↥S → A) := (atom S z).indicator (fun _ => (1:ℝ))
  let v (z : ↥S → A) := fun x => f (overwrite S x z)
  have hm (z : ↥S → A) : Measurable[F] (v z) := hf.comp (measurable_overwrite S z)
  have hu (z : ↥S → A) : Integrable (u z) M :=
    (integrable_const _).indicator (measurable_atom _)
  have hv (z : ↥S → A) : Integrable (u z * v z) M :=
    (hu z).mul_bdd ((hm z).mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)
  have ha : Nonempty A := ⟨a⟩
  have hx (z) : M[u z * v z | F] =ᵐ[M]
      fun x => (region Q S x (fun _ => a)).mass z * v z x :=
    (condExp_mul_of_stronglyMeasurable_right (hm z).stronglyMeasurable (hv z) (hu z)).trans
      ((h.agrees E (fun _ => a) z).symm.mul (EventuallyEq.rfl (f := v z)))
  have hp : ∑ z, u z * v z = f := partition S f
  have hsum := condExp_finsetSum (μ := M) (s := Finset.univ)
    (f := fun z => u z * v z) (fun z _ => hv z) F
  rw [hp] at hsum
  refine (hsum.trans ?_).symm
  filter_upwards [ae_all_iff.mpr hx] with x hxf
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun z _ => hxf z

end UniqueCFT.Report.Null
end
