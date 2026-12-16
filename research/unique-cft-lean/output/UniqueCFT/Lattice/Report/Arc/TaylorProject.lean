module

public import UniqueCFT.Lattice.Report.Arc.TaylorSlot

/-! The Taylor sum is functorial for a map of finite real algebras,
even when the chosen bases and truncation orders are unrelated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A B E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B) (q : A ⊗[ℝ] E) {f : E → ℝ}

namespace Jet

theorem upper (f : E → ℝ) {n : ℕ} (hn : b.order ≤ n) : coeff b q f n = 0 := by
  have h : coeff b q f n ∈ b.ideal ^ b.order :=
    Ideal.pow_le_pow_right hn (mem b q f n)
  rw [Base.ideal,b.nil,Ideal.mem_bot] at h
  exact h

theorem extend (f : E → ℝ) {n : ℕ} (hn : b.order ≤ n) :
    taylor b q f = ∑ j ∈ Finset.range n, coeff b q f j := by
  rw [expansion]
  exact Finset.sum_subset (Finset.range_mono hn) fun j _ hj =>
    upper b q f (le_of_not_gt (mt Finset.mem_range.mpr hj))

theorem project (n : ℕ) (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    π (coeff b q f n) = coeff c (π.toLinearMap.rTensor E q) f n := by
  induction n generalizing f with
  | zero => rw [zero,zero,AlgHom.commutes,project_origin b q c π]
  | succ n ih =>
    let Q := π.toLinearMap.rTensor E q
    have hf' : AnalyticAt ℝ f (coefficient c.residue.toLinearMap Q) := by
      unfold Q
      rwa [project_origin b q c π]
    apply smul_right_injective B (show (n:ℝ)+1 ≠ 0 by positivity)
    dsimp only
    rw [← map_smul,step b q n hf,step c Q n hf',map_sum]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
      (project_increment b q c π (slot c Q n hf'))
    rw [map_mul,ih (analytic_diff q i hf)]
    rfl

end Jet

theorem taylor_project (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    π (taylor b q f) = taylor c (π.toLinearMap.rTensor E q) f := by
  rw [Jet.extend b q f (le_max_left _ c.order),Jet.extend c _ f (le_max_right b.order _),map_sum]
  exact Finset.sum_congr rfl fun n _ => Jet.project b c π q n hf

end UniqueCFT.Report.Arc
end
