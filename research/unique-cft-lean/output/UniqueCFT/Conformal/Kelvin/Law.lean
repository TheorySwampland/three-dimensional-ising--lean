module

public import UniqueCFT.Conformal.Kelvin.Record
public import UniqueCFT.Conformal.Kelvin.Moment
public import UniqueCFT.Analysis.Coupling.Involution
public import UniqueCFT.Field.MomentDetermination
import Mathlib.MeasureTheory.Constructions.Projective

/-! The Kelvin action on test measurements has an exact
measure-preserving involution on the original field space. Each
compactly supported measurement avoiding the pole transforms
almost surely, without having to interpret a singular Schwartz test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open MeasureTheory Filter Set QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ι : Type} [Fintype ι]

def change (Δ : ℝ) (i : Probe) : Probe := ⟨test Δ i i.2,test_good Δ i i.2⟩

def relabel (Δ : ℝ) (x : Probe → ℝ) : Probe → ℝ := x ∘ change Δ

theorem measurable_relabel (Δ : ℝ) : Measurable (relabel Δ) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem relabel_twice (Δ : ℝ) : Function.Involutive (relabel Δ) := by
  intro x
  funext i
  exact congrArg x (Subtype.ext (test_twice Δ i i.2))

private theorem linear_probe (Δ : ℝ) (f : ι → Probe) (L : StrongDual ℝ (ι → ℝ)) :
    ∃ g : Probe, ∀ ω : TemperedField,
      L (fun i => read ω (f i)) = read ω g ∧
      L (fun i => read ω (change Δ (f i))) = read ω (change Δ g) := by
  classical
  let A (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  let F : RealTest := ∑ i, A i 1 • (f i).val
  let K := ⋃ i, tsupport ⇑(f i).val
  have hc : IsCompact K := isCompact_iUnion fun i => (f i).2.1
  have hs : tsupport ⇑F ⊆ K := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra hn
    apply hx
    unfold F
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : (f i).val x = 0 :=
      not_not.mp (fun h => hn (mem_iUnion.mpr ⟨i,subset_tsupport _ h⟩))
    simp [hz]
  have hg : Good F := by
    refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,fun h => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs h)
    exact (f i).2.2 hi
  have he : test Δ F hg = ∑ i, A i 1 • (change Δ (f i)).val := by
    ext x
    rw [test_apply,sum_apply]
    rw [sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ (A i 1) _
  refine ⟨⟨F,hg⟩,fun ω => ?_⟩
  have hu (v : ι → Probe) : L (fun i => read ω (v i)) = ω (∑ i, A i 1 • (v i).val) := by
    rw [← L.sum_comp_single,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change A i (ω (v i).val) = ω (A i 1 • (v i).val)
    rw [map_smul,smul_eq_mul,mul_comm]
    simpa only [smul_eq_mul,mul_one] using (A i).map_smul (ω (v i).val) 1
  refine ⟨hu f,?_⟩
  change L _ = ω (test Δ F hg)
  rw [he]
  exact hu (fun i => change Δ (f i))

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

include hμ hcf

theorem characteristic (i : Probe) :
    fieldCharacteristic μ (change Δ i) = fieldCharacteristic μ i := by
  refine (fieldCharacteristic_hasSum hμ (change Δ i).2.1).unique
    ((fieldCharacteristic_hasSum hμ i.2.1).congr_fun ?_)
  intro n
  have h : (∫ ω : TemperedField, (ω (change Δ i))^n ∂μ.toMeasure) =
      ∫ ω : TemperedField, (ω i)^n ∂μ.toMeasure := by
    simpa only [change,mixedMoment,Fin.prod_const] using
      mixed hμ hcf (fun _ : Fin n => i.val) (fun _ => i.2)
  rw [h]

theorem joint (f : ι → Probe) :
    μ.toMeasure.map (fun ω i => read ω (change Δ (f i))) =
      μ.toMeasure.map (fun ω i => read ω (f i)) := by
  have hm (v : ι → Probe) : Measurable (fun ω i => read ω (v i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (v i)).comp measurable_read
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨g,hg⟩ := linear_probe Δ f L
  have h₁ : L ∘ (fun ω i => read ω (f i)) = (fun ω : TemperedField => ω g) :=
    funext fun ω => (hg ω).1
  have h₂ : L ∘ (fun ω i => read ω (change Δ (f i))) =
      (fun ω : TemperedField => ω (change Δ g)) := funext fun ω => (hg ω).2
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (hm (fun i => change Δ (f i))),
    Measure.map_map L.continuous.measurable (hm f),h₁,h₂,
    ← fieldCharacteristic_eq_charFun,← fieldCharacteristic_eq_charFun]
  exact characteristic hμ hcf g

theorem law : μ.toMeasure.map (relabel Δ ∘ read) = μ.toMeasure.map read := by
  let P (J : Finset Probe) := μ.toMeasure.map (fun ω i => read ω (i : J))
  refine IsProjectiveLimit.unique (α := fun _ : Probe => ℝ) (P := P) ?_ ?_
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict _)
      ((measurable_relabel Δ).comp measurable_read)]
    exact joint hμ hcf (fun i : J => i.val)
  · exact fun J => Measure.map_map (Finset.measurable_restrict _) measurable_read

theorem sample :
    ∃ φ : TemperedField ≃ᵐ TemperedField, φ.symm = φ ∧
      MeasurePreserving φ μ.toMeasure μ.toMeasure ∧
      ∀ f : RealTest, ∀ hf : Good f, ∀ᵐ ω ∂μ.toMeasure, φ ω f = ω (test Δ f hf) := by
  let : MeasurableEq TemperedField := measurable_eq
  obtain ⟨d,hd,he⟩ := decoder hμ
  obtain ⟨φ,hφ,hp,ht⟩ := Coupling.lift_involution measurable_read hd (measurable_relabel Δ)
    he (relabel_twice Δ) (law hμ hcf)
  exact ⟨φ,hφ,hp,fun f hf => ht (fun x => x ⟨f,hf⟩) (measurable_pi_apply _)⟩

end UniqueCFT.Kelvin
end
