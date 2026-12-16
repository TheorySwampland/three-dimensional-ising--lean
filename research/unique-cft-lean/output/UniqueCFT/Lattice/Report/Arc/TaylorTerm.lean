module

public import UniqueCFT.Lattice.Report.Arc.Taylor
public import UniqueCFT.Lattice.Report.Arc.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The homogeneous Taylor coefficients take values in the corresponding
powers of the augmentation ideal. Equal germs have equal coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null Filter
open scoped TensorProduct Classical Topology

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Base A) (q : A ⊗[ℝ] E)
    {f g : E → ℝ}

namespace Jet

def coeff (f : E → ℝ) (n : ℕ) : A :=
  ∑ r : Fin n → Slots A,
    (iteratedFDeriv ℝ n f (coefficient B.residue.toLinearMap q)
      (fun k => directions q (r k)) / (n.factorial:ℝ)) •
        ∏ k, infinitesimal B (r k)

theorem zero (f : E → ℝ) : coeff B q f 0 =
    algebraMap ℝ A (f (coefficient B.residue.toLinearMap q)) := by
  simp [coeff,iteratedFDeriv_zero_apply,Algebra.algebraMap_eq_smul_one]

theorem expansion (f : E → ℝ) :
    taylor B q f = ∑ n ∈ Finset.range B.order, coeff B q f n := by
  have ho := Resampling.positive_order B
  conv_rhs => rw [← Nat.sub_add_cancel ho,Finset.sum_range_succ',zero]
  rw [add_comm]
  rfl

theorem mem (f : E → ℝ) (n : ℕ) : coeff B q f n ∈ B.ideal ^ n := by
  refine Ideal.sum_mem _ fun r _ => ?_
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_left
  have hm (i : Fin n) (_ : i ∈ Finset.univ) : infinitesimal B (r i) ∈ B.ideal :=
    residue_infinitesimal B (r i)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Ideal.prod_mem_prod (I := fun _ => B.ideal) hm

theorem vanishes {i j : ℕ} (h : B.order ≤ i+j) (f g : E → ℝ) :
    coeff B q f i * coeff B q g j = 0 := by
  have ha := Ideal.mul_mem_mul (mem B q f i) (mem B q g j)
  rw [← pow_add] at ha
  have hb : _ ∈ B.ideal ^ B.order := Ideal.pow_le_pow_right h ha
  rw [Base.ideal,B.nil] at hb
  exact hb

theorem congr (n : ℕ) (h : f =ᶠ[𝓝 (coefficient B.residue.toLinearMap q)] g) :
    coeff B q f n = coeff B q g n := by
  rw [coeff,coeff,(h.iteratedFDeriv ℝ n).eq_of_nhds]

theorem add (n : ℕ)
    (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q)) :
    coeff B q (fun x => f x + g x) n = coeff B q f n + coeff B q g n := by
  change coeff B q (f+g) n = _
  simp only [coeff,iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt,
    add_apply,add_div,add_smul,Finset.sum_add_distrib]

end Jet

theorem taylor_congr (h : f =ᶠ[𝓝 (coefficient B.residue.toLinearMap q)] g) :
    taylor B q f = taylor B q g := by
  rw [Jet.expansion,Jet.expansion]
  exact Finset.sum_congr rfl fun n _ => Jet.congr B q n h

theorem taylor_add
    (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun x => f x + g x) = taylor B q f + taylor B q g := by
  simp only [Jet.expansion,Jet.add B q _ hf hg,Finset.sum_add_distrib]

end UniqueCFT.Report.Arc
end
