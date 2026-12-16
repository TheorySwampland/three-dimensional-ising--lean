module

public import UniqueCFT.Lattice.Report.Arc.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Coordinatewise limits of Taylor evaluations in a finite residue
algebra. Taking one derivative in a fixed direction shifts the jet
order by one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Filter Null
open scoped TensorProduct Classical Topology

variable {A E F G : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Filter ℕ}

theorem taylor_limit (B : Base A) (q : A ⊗[ℝ] E) (J : E →L[ℝ] F) (l : A →ₗ[ℝ] ℝ)
    {x : E} (hx : coefficient B.residue.toLinearMap q = x)
    {f : E → ℝ} {g : ℕ → F → ℝ}
    (h : ∀ n, ∀ v : Fin n → E, Tendsto (fun j => iteratedFDeriv ℝ n (g j) (J x) (J ∘ v))
      U (𝓝 (iteratedFDeriv ℝ n f x v))) :
    Tendsto (fun j => l (taylor B (J.toLinearMap.baseChange A q) (g j))) U
      (𝓝 (l (taylor B q f))) := by
  have hv : Tendsto (fun j => g j (J x)) U (𝓝 (f x)) := h 0 Fin.elim0
  simp only [taylor,term,directions,coefficient_baseChange,ContinuousLinearMap.coe_coe,hx,
    map_add,map_sum,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul]
  refine (hv.mul_const _).add (tendsto_finsetSum _ fun n _ =>
    tendsto_finsetSum _ fun r _ => ?_)
  exact ((h (n+1) (fun k => directions q (r k))).div_const _).mul_const _

theorem jet_derivative [CompleteSpace G] {f : E → G} {x : E} (ha : AnalyticAt ℝ f x)
    (L : G →L[ℝ] ℝ) (y : E) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun u => L (fderiv ℝ f u y)) x v =
      L (iteratedFDeriv ℝ (n+1) f x (Fin.snoc v y)) := by
  let T : (E →L[ℝ] G) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.apply ℝ G y)
  have hd : ContDiffAt ℝ n (fderiv ℝ f) x := ha.fderiv.contDiffAt
  change iteratedFDeriv ℝ n (T ∘ fderiv ℝ f) x v = _
  rw [T.iteratedFDeriv_comp_left hd (i := n) le_rfl,
    iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  rfl

theorem derivative_limit [CompleteSpace G] (B : Base A) (q : A ⊗[ℝ] E)
    (J : E →L[ℝ] F) (L : G →L[ℝ] ℝ) (l : A →ₗ[ℝ] ℝ)
    {x : E} (hx : coefficient B.residue.toLinearMap q = x)
    {f : E → G} {g : ℕ → F → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : ∀ j, AnalyticAt ℝ (g j) (J x))
    (h : ∀ n, ∀ v : Fin n → E, Tendsto (fun j => iteratedFDeriv ℝ n (g j) (J x) (J ∘ v))
      U (𝓝 (L (iteratedFDeriv ℝ n f x v)))) (y : E) :
    Tendsto (fun j => l (taylor B (J.toLinearMap.baseChange A q)
      (fun u => fderiv ℝ (g j) u (J y)))) U
      (𝓝 (l (taylor B q (fun u => L (fderiv ℝ f u y))))) := by
  refine taylor_limit B q J l hx ?_
  intro n v
  rw [jet_derivative hf]
  refine (h (n+1) (Fin.snoc v y)).congr fun j => ?_
  rw [Fin.comp_snoc]
  exact (jet_derivative (hg j) (ContinuousLinearMap.id ℝ ℝ) (J y) n (J ∘ v)).symm

end UniqueCFT.Report.Arc
end
