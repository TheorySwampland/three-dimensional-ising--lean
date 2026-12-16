module

public import UniqueCFT.Lattice.Report.Restart.Marker
public import UniqueCFT.Lattice.Report.Restart.Relative
public import UniqueCFT.Lattice.Report.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact realization of the scalar comparison inside each physical
transition. The fine table defines a genuine tempered field, so the
identity retained from the screening menu applies at every input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTInfra.Foundation QFTModel.Ising3D Response Response.Block Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D t α : ℝ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
    {A : Type} {hn : 0 < n}

def tableField (n : ℕ) (t : ℝ) (H : A → ℝ) (x : Table n A) : TemperedField :=
  (t * ((n:ℝ)^3)⁻¹) • ∑ i : Index n, H (x i) •
    (BoundedContinuousFunction.evalCLM ℝ (latticePoint (n:ℝ)⁻¹ i.val)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Point 2) ℝ)

theorem tableField_apply (n : ℕ) (t : ℝ) (H : A → ℝ) (x : Table n A) (f : RealTest) :
    tableField n t H x f = t * U n f H x := by
  simp only [tableField,U,smul_apply,sum_apply,
    smul_eq_mul,mul_assoc]
  apply congrArg (t * ·)
  apply congrArg (((n:ℝ)^3)⁻¹ * ·)
  exact Finset.sum_congr rfl fun i _ => mul_comm (H (x i)) (weight n f i.val)

theorem Marker.block (M : Marker P) (i : P.menu.I) (t : ℝ) (x : Table n P.menu.A) :
    ((P.menu.rule i).block n t P.menu.mark x).mean P.menu.mark =
      profile (t * U n M.test P.menu.mark x) := by
  have h := M.value i (tableField n t P.menu.mark x)
  change ((P.menu.rule i).law (fun j =>
    tableField n t P.menu.mark x ((P.menu.rule i).test j))).mean P.menu.mark = _ at h
  simp only [tableField_apply] at h
  exact h

theorem follows_kernel (h : W.Follows Y hn t) (σ : SpinConfiguration) :
    (Y.copies 0).kernel σ = (P.menu.rule Y.slot).effective n t P.menu.mark W.copies σ := by
  obtain ⟨a⟩ := ((W.copies 0).kernel σ).nonempty
  have he := h a 0 σ
  unfold Allowed.copies at he
  rw [Formula.update_kernel,smul_zero] at he
  simpa only [Allowed.copies,add_zero] using he

theorem Marker.follows (M : Marker P) (h : W.Follows Y hn (α * W.referenceGain n)) :
    mark Y = transformed W n M.test α := by
  funext σ
  rw [mark,reading,follows_kernel h,Formula.effective,Law.bind_mean,transformed_eq]
  exact congrArg ((entries W.copies n).kernel σ).mean (funext (M.block Y.slot _))

theorem Marker.reference_contract (M : Marker P) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
      {hn : 0 < n} {D α : ℝ}, W.Follows Y hn (α * W.referenceGain n) →
      V.Follows Z hn (α * V.referenceGain n) → |α| ≤ 2 →
      Close W V D → 0 < D → Close Y Z (D/2) := by
  filter_upwards [eventually_transform P M.test (show 0 < (1:ℝ)/4 by norm_num)] with n he
  intro s W V Y Z hn D α hy hz ha h hd
  rw [Close,M.follows hy,M.follows hz]
  exact (he h hd ha).trans_eq (by ring)

end UniqueCFT.Report.Restart
end
