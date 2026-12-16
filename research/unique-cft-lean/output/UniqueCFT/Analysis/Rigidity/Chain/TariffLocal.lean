module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffBound
public import UniqueCFT.Analysis.Rigidity.Chain.TariffDecrease
public import UniqueCFT.Analysis.Rigidity.Chain.TariffOscillation
public import UniqueCFT.Analysis.Rigidity.Chain.WeakLocal
import Mathlib.Tactic.Linarith

/-!
# Local primitives for analytic residuals

The same exponent controls the end charge and the logarithmic loss
in the velocity field. Once this exponent is fixed, an arbitrary
error tolerance determines a lower bound for the rate of descent.
Only then do we choose the small ball. Its radius is independent
of the number of edges in the path defining the primitive.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {A : ℝ}

private theorem speed_choice {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∃ M ≥ (8:ℝ), B ≤ ε*M/16 := by
  refine ⟨max 8 (16*B/ε),le_max_left _ _,?_⟩
  have h := (div_le_iff₀ he).mp (le_max_right 8 (16*B/ε))
  linarith only [h]

theorem local_weak (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hg : ContDiffAt ℝ 1 G 0)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ a b,
      |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤ A*‖f x‖*‖a‖*‖b‖) :
    WeakLocal f (paired G f) := by
  obtain ⟨K,hK,R,hR,hh⟩ := relative hf hg hs
  obtain ⟨β,hβ,hv⟩ := velocity hf hz hg.continuousAt hs
  intro ε he
  obtain ⟨δ,hδ,hbound⟩ := bound (E := E) hβ he hK
  obtain ⟨M,hM,hpay⟩ := speed_choice he (K*(4+(K+1)*1))
  have ht : ∀ᶠ x in 𝓝 (0:E), ‖f x‖ ≤ δ :=
    hf.continuousAt.norm.eventually (ge_mem_nhds (by simpa only [hz,norm_zero] using hδ))
  obtain ⟨s,hs',ha⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hf.eventually_analyticAt.and ht)
  obtain ⟨r,hr,U,hU⟩ := hv M (by linarith only [hM]) (min R s) (lt_min hR hs')
  have hd (x : E) (hx : x ∈ closedBall (0:E) r) :=
    ha (closedBall_subset_closedBall (hr.2.trans (min_le_right _ _)) hx)
  have hreg (x : E) (hx : x ∈ closedBall (0:E) r) :=
    hh x (closedBall_subset_closedBall (hr.2.trans (min_le_left _ _)) hx)
  have hdiff (x : E) (hx : x ∈ closedBall (0:E) r) : DifferentiableAt ℝ f x :=
    (hd x hx).1.differentiableAt
  have hi := closedBall_subset_closedBall (x := (0:E)) (hr.2.trans (min_le_left _ _))
  have hh' := fun (x : E) (hx : x ∈ closedBall (0:E) r) => (hreg x hx).2.2.2
  have hdec := decrease hβ he hK hM hpay hdiff (fun x hx =>
    ⟨(hreg x hx).1,(hreg x hx).2.1,(hreg x hx).2.2.1,fun y hy => hh' x hx y (hi hy)⟩) hU
  obtain ⟨H,hH⟩ := hbound (v := fun x => ‖f x‖) (ω := paired G f)
    (isCompact_closedBall (0:E) r) (mem_closedBall_self hr.1.le)
    (fun x _ => norm_nonneg (f x)) (by rw [hz,norm_zero])
    (fun x hx => (hdiff x hx).continuousAt.norm.continuousWithinAt)
    (fun x hx => (hreg x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hreg x hx).2.1)
    (fun x hx y hy => (abs_norm_sub_norm_le _ _).trans
      (((hreg x hx).2.2.2 y (closedBall_subset_closedBall
        (hr.2.trans (min_le_left _ _)) hy)).1))
    (fun x hx => (hd x hx).2) hdec
  exact ⟨_,closedBall_mem_nhds _ hr.1,H,ε,le_rfl,hH⟩

end UniqueCFT.Rigidity.Chain.Tariff
end
