module

public import UniqueCFT.Lattice.Report.Oriented
import Mathlib.Tactic.Linarith

/-! An explicit finite formula for every future block update. Averaging
the original recipe with its reversal ensures exact symmetry even at
vectors which are never attained by any magnetic field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Mixing
open Entropy (Pattern)
open scoped Classical

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}

/-- A globally regular rule with an explicit probing family and a
positive probability floor on the entire vector space. -/
structure Formula (φ : A → A) (r m : ℝ) where
  I : Type
  [index : Fintype I]
  test : I → RealTest
  interior : ∀ i, HasCompactSupport ⇑(test i) ∧ tsupport ⇑(test i) ⊆ Metric.ball 0 r
  law : (I → ℝ) → Law A
  regular : ∀ b, RegularScalar (fun z => (law z).mass b)
  lower : ∀ z b, m ≤ (law z).mass b
  symmetric : ∀ z b, (law (-z)).mass (φ b) = (law z).mass b

attribute [instance] Formula.index

namespace Formula

variable (F : Formula φ r m)

def sensor : Sensor A := Sensor.windows F.test F.law (fun b => (F.regular b).continuous)

theorem sensor_regular : F.sensor.Regular r m :=
  ⟨F.I, F.index, F.test, F.law, F.interior, F.regular, F.lower, fun _ => rfl⟩

theorem sensor_flip (ω : TemperedField) (b : A) :
    (F.sensor.read (-ω)).mass (φ b) = (F.sensor.read ω).mass b :=
  F.symmetric (fun i => ω (F.test i)) b

theorem rule_flip {ν : CriticalState} {p : NormalizationTest} {a : ℝ} {s : Finset Site}
    (hs : F.sensor.Supported ν p a s) (x : Pattern s) (b : A) :
    (F.sensor.rule ν p a s (reversePattern x)).mass (φ b) =
      (F.sensor.rule ν p a s x).mass b := by
  rw [Sensor.rule_reverse hs]
  exact F.sensor_flip _ _

private def symmetrize (hφ : Function.Involutive φ) (p q : Law A) : Law A where
  mass b := (1/2) * (p.mass b + q.mass (φ b))
  positive b := mul_pos (by norm_num) (add_pos (p.positive _) (q.positive _))
  total := by
    have he : ∑ b, q.mass (φ b) = 1 :=
      (Equiv.sum_comp (Function.Involutive.toPerm φ hφ) q.mass).trans q.total
    rw [← Finset.mul_sum, Finset.sum_add_distrib, p.total, he]
    norm_num

private theorem sensor_ext {P Q : Sensor A} (h : P.read = Q.read) : P = Q := by
  cases P
  cases Q
  exact Sensor.mk.injEq .. |>.mpr h

/-- Symmetrization is an exact extension of the given rule. -/
theorem exists_of_regular {P : Sensor A} (hφ : Function.Involutive φ) (hr : P.Regular r m)
    (hf : ∀ ω b, (P.read (-ω)).mass (φ b) = (P.read ω).mass b) :
    ∃ F : Formula φ r m, F.sensor = P := by
  obtain ⟨I, hI, f, K, hi, hk, hm, he⟩ := hr
  let L : (I → ℝ) →L[ℝ] (I → ℝ) := -ContinuousLinearMap.id ℝ _
  let T := fun x => symmetrize hφ (K x) (K (-x))
  have ht (b : A) : RegularScalar (fun z => (T z).mass b) :=
    ((hk b).add ((hk (φ b)).comp L)).const_mul _
  have hl (x : I → ℝ) (b : A) : m ≤ (T x).mass b := by
    unfold T symmetrize
    dsimp
    linarith only [hm x b, hm (-x) (φ b)]
  have hs (x : I → ℝ) (b : A) : (T (-x)).mass (φ b) = (T x).mass b := by
    simp only [T, symmetrize, hφ b, neg_neg, add_comm]
  let G : Formula φ r m := ⟨I, f, hi, T, ht, hl, hs⟩
  refine ⟨G, ?_⟩
  apply sensor_ext
  funext ω
  ext b
  change (1 / 2 : ℝ) * ((K (fun i => ω (f i))).mass b +
    (K (fun i => (-ω) (f i))).mass (φ b)) = _
  rw [← he, ← he, hf]
  ring

end Formula
end UniqueCFT.Report
end
