module

public import UniqueCFT.Lattice.Report.Arc.TaylorProduct
public import UniqueCFT.Lattice.Report.Arc.TaylorCompose
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Analytic.Constructions

/-! Taylor evaluation preserves finite products and ratios with
nonvanishing denominator. The inverse is an actual ring inverse. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null Filter
open scoped TensorProduct Classical Topology

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Base A) (q : A ⊗[ℝ] E)
    {f g : E → ℝ}

theorem taylor_div_mul (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q))
    (hn : g (coefficient B.residue.toLinearMap q) ≠ 0) :
    taylor B q (fun x => f x / g x) * taylor B q g = taylor B q f := by
  rw [← taylor_mul B q (f := fun x => f x / g x) (hf.div hg hn) hg]
  exact taylor_congr B q ((hg.continuousAt.eventually_ne hn).mono
    (fun x h => div_mul_cancel₀ (f x) h))

theorem taylor_isUnit (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q))
    (hn : g (coefficient B.residue.toLinearMap q) ≠ 0) :
    IsUnit (taylor B q g) := by
  have hh := taylor_div_mul B q (f := fun _ => 1) analyticAt_const hg hn
  rw [taylor_const,map_one,mul_comm] at hh
  exact IsUnit.of_mul_eq_one _ hh

theorem taylor_div (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q))
    (hn : g (coefficient B.residue.toLinearMap q) ≠ 0) :
    taylor B q (fun x => f x / g x) = taylor B q f * Ring.inverse (taylor B q g) :=
  (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (taylor_isUnit B q hg hn)).mpr
    (taylor_div_mul B q hf hg hn)

theorem taylor_inv (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q))
    (hn : g (coefficient B.residue.toLinearMap q) ≠ 0) :
    taylor B q (fun x => (g x)⁻¹) = Ring.inverse (taylor B q g) := by
  simpa only [one_div,taylor_const,map_one,one_mul] using
    taylor_div B q (f := fun _ => 1) analyticAt_const hg hn

theorem taylor_finprod {ι : Type} (S : Finset ι) (v : ι → E → ℝ)
    (h : ∀ i ∈ S, AnalyticAt ℝ (v i) (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun x => ∏ i ∈ S, v i x) = ∏ i ∈ S, taylor B q (v i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,taylor_const,map_one]
  | @insert i S hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ j (hj : j ∈ S) := h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi,taylor_mul B q h₁ (S.analyticAt_fun_prod h₂),ih h₂]

theorem taylor_prod {ι : Type} [Fintype ι] (v : ι → E → ℝ)
    (h : ∀ i, AnalyticAt ℝ (v i) (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun x => ∏ i, v i x) = ∏ i, taylor B q (v i) :=
  taylor_finprod B q _ v fun i _ => h i

end UniqueCFT.Report.Arc
end

