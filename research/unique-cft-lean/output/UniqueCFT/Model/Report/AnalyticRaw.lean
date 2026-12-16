module

public import UniqueCFT.Model.Report.Analytic
public import UniqueCFT.Model.Report.Even
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Impose even symmetry on both arguments of the analytic map.
Every physically realized step is unchanged by the two projections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.AnalyticChart

open Filter QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {J : E →L[ℝ] Space P.menu.A} {K : Set E} {x : E} {R : E → E}

set_option synthInstance.maxHeartbeats 100000

def of_raw (hinj : Function.Injective J) (hK : IsCompact K) (hcover : B.domain ⊆ J '' K)
    (hx : x ∈ K) (hq : J x ∈ B.domain)
    (Q : E →L[ℝ] E) (hQ : ∀ y, J (Q y) = Projection.symmetry P w a (J y))
    (ha : AnalyticAt ℝ R x) (hd : IsCompactOperator (fderiv ℝ R x))
    (hc : ∀ v, J (fderiv ℝ R x v) = D.derivativeLimit (J x) (J v))
    (he : ∀ᶠ y in 𝓝 x, y ∈ K → J y ∈ B.domain → R y ∈ K ∧ J (R y) = B.step (J y)) :
    AnalyticChart D B (J x) := by
  have hf (y) (hy : J y ∈ P.states w a) : Q y = y :=
    hinj ((hQ y).trans (Projection.symmetry_states hy))
  have hfix := hf x (B.source hq)
  let S := Q ∘ R ∘ Q
  have hR : AnalyticAt ℝ R (Q x) := hfix.symm ▸ ha
  have hS : AnalyticAt ℝ S x := (Q.analyticAt _).comp (hR.comp (Q.analyticAt x))
  have hD : fderiv ℝ S x = Q.comp ((fderiv ℝ R x).comp Q) := by
    have h := (Q.hasFDerivAt.comp x
      (hR.differentiableAt.hasFDerivAt.comp x Q.hasFDerivAt)).fderiv
    rw [hfix] at h
    exact h
  refine ⟨E,J,hinj,K,hK,hcover,x,hx,rfl,S,hS,?_,?_,?_⟩
  · rw [hD]
    exact (hd.comp_clm Q).clm_comp Q
  · intro v
    rw [hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      hQ,hc,hQ,D.evenDerivative_apply]
  filter_upwards [he] with y hy hyK hyD
  obtain ⟨hry,hey⟩ := hy hyK hyD
  have hfix' := hf (R y) (hey.symm ▸ B.target hyD)
  simp only [S,Function.comp_apply,hf y (B.source hyD),hfix']
  exact ⟨hry,hey⟩

end UniqueCFT.Report.Radial.AnalyticChart
end
