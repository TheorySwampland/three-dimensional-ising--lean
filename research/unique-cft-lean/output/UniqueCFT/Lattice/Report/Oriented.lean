module

public import UniqueCFT.Lattice.Report.Reversal
public import UniqueCFT.Lattice.Report.Recipe
import Mathlib.Algebra.BigOperators.Field

/-! A private fair orientation makes a sensor equivariant, without
restricting the original quadrature grid. Each oriented letter has the
same row error as the original letter in the appropriate spin coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D Mixing
open Annulus (core zone)
open Entropy (Pattern readPattern)
open scoped Classical

variable {A : Type} [Fintype A]

def Law.oriented (p q : Law A) : Law (A × Bool) where
  mass z := (1/2) * (if z.2 then p else q).mass z.1
  positive z := mul_pos (by norm_num) (Law.positive _ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Finset.sum_add_distrib,
      ← Finset.mul_sum, Law.total]
    norm_num

namespace Sensor

def oriented (F : Sensor A) : Sensor (A × Bool) where
  read ω := (F.read ω).oriented (F.read (-ω))
  continuous z := by
    rcases z with ⟨a,b⟩
    cases b
    · exact ((F.continuous a).comp continuous_neg).const_mul (1/2)
    · exact (F.continuous a).const_mul (1/2)

theorem oriented_flip (F : Sensor A) (ω : TemperedField) (a : A) (b : Bool) :
    (F.oriented.read (-ω)).mass (a,!b) = (F.oriented.read ω).mass (a,b) := by
  cases b <;> simp [oriented, Law.oriented]

variable {ν : CriticalState} {p : NormalizationTest} {a m u : ℝ}
  {s : Finset Site} {F : Sensor A}

theorem Supported.oriented (h : F.Supported ν p a s) : F.oriented.Supported ν p a s := by
  intro σ τ he
  refine congrArg₂ Law.oriented (h σ τ he) ?_
  rw [← field_reverse, ← field_reverse]
  exact h _ _ fun i hi => congrArg (!·) (he i hi)

theorem Regular.oriented (h : F.Regular u m) : F.oriented.Regular u ((1/2) * m) := by
  obtain ⟨I, hI, f, K, hf, hk, hm, he⟩ := h
  let L : (I → ℝ) →L[ℝ] (I → ℝ) := -ContinuousLinearMap.id ℝ _
  refine ⟨I, hI, f, fun x => (K x).oriented (K (-x)), hf, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    cases b
    · exact ((hk a).comp L).const_mul (1/2)
    · exact (hk a).const_mul (1/2)
  · rintro x ⟨a,b⟩
    cases b
    · exact mul_le_mul_of_nonneg_left (hm (-x) a) (by norm_num : (0:ℝ) ≤ 1/2)
    · exact mul_le_mul_of_nonneg_left (hm x a) (by norm_num : (0:ℝ) ≤ 1/2)
  · intro ω
    exact congrArg₂ Law.oriented (he ω) (he (-ω))

theorem rule_reverse (h : F.Supported ν p a s) (x : Pattern s) :
    F.rule ν p a s (reversePattern x) =
      F.read (-normalizedMagnetization ν p a (extendSpin s x)) := by
  rw [← field_reverse]
  apply h
  intro i hi
  simp [extendSpin, hi, reversePattern]

theorem loss_oriented (h : F.Supported ν p a s) (t : Finset Site) (z : A × Bool) :
    loss (microscopic ν s) (microscopic ν t) (F.oriented.rule ν p a s)
        (kernel ν s t) z =
      loss (microscopic ν s) (microscopic ν t) (F.rule ν p a s) (kernel ν s t) z.1 := by
  rcases z with ⟨i,b⟩
  cases b
  · rw [← loss_reverse ν (F.rule ν p a s) i t]
    refine loss_proportional _ _ _ (by norm_num : (0 : ℝ) < 1 / 2) (fun x => ?_)
    rw [Function.comp_apply, rule_reverse h]
    rfl
  · exact loss_proportional _ _ _ (by norm_num : (0 : ℝ) < 1 / 2) fun _ => rfl

end Sensor

theorem Letter.oriented {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {u v U ε : ℝ} {F : Sensor A} (h : Letter ν p μ u v U ε F) :
    Letter ν p μ u v U ε F.oriented := by
  obtain ⟨⟨m, hm, hfloor⟩, hs⟩ := h
  refine ⟨⟨(1/2)*m, by positivity, ?_⟩, ?_⟩
  · rintro ω ⟨i,b⟩
    cases b
    · exact mul_le_mul_of_nonneg_left (hfloor (-ω) i) (by norm_num : (0:ℝ) ≤ 1/2)
    · exact mul_le_mul_of_nonneg_left (hfloor ω i) (by norm_num : (0:ℝ) ≤ 1/2)
  · exact hs.mono fun _ ha => ⟨ha.1.oriented, fun z =>
      (Sensor.loss_oriented ha.1 _ z).trans_le (ha.2 z.1)⟩

end UniqueCFT.Report
end
