module

public import UniqueCFT.Lattice.Report.Vector.Read
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The derivative is the norm limit of compact operators. Its
readings determine every coordinate because all finite trials retain
the radial normalization, which is closed under norm convergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Set Filter Metric
open scoped Classical ENNReal Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {K : Set (Space P.menu.A)} {u : Space P.menu.A}

def derivativeLimit (u : Space P.menu.A) : Space P.menu.A →L[ℝ] Space P.menu.A :=
  D.vectorDerivative 0 u +
    ∑' j : ℕ, (D.vectorDerivative (j+1) u - D.vectorDerivative j u)

theorem uniform_limit {c : ℕ → ℝ} (hc : Summable c)
    (hh : ∀ᶠ j in atTop, ∀ u ∈ K,
      ‖D.vectorDerivative (j+1) u - D.vectorDerivative j u‖ ≤ c j) :
    TendstoUniformlyOn D.vectorDerivative D.derivativeLimit atTop K := by
  let F := fun j : ℕ => fun x => D.vectorDerivative (j+1) x - D.vectorDerivative j x
  have hu := tendstoUniformlyOn_tsum_nat_eventually (f := F) (s := K) hc hh
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    hu ε he] with j hj
  intro x hx
  have ht := hj x hx
  unfold F at ht
  rw [Finset.sum_range_sub (fun i => D.vectorDerivative i x)] at ht
  rw [dist_eq_norm] at ht ⊢
  refine lt_of_eq_of_lt (congrArg norm ?_) ht
  unfold derivativeLimit
  abel

variable (ht : Tendsto (fun j => D.vectorDerivative j u) atTop (𝓝 (D.derivativeLimit u)))
include ht

theorem compact_of_tendsto : IsCompactOperator (D.derivativeLimit u) :=
  isCompactOperator_of_tendsto ht (.of_forall fun j => D.vectorDerivative_compact j u)

theorem read_of_tendsto (h : Space P.menu.A) (x : Site → P.menu.A) :
    Tendsto (fun j => fderiv ℝ (D.trial (8*j) x) u h) atTop
      (𝓝 (read w x (D.derivativeLimit u h))) := by
  have he : Tendsto (fun j => D.vectorDerivative j u h) atTop (𝓝 (D.derivativeLimit u h)) :=
    ((ContinuousLinearMap.apply ℝ (Space P.menu.A) h).continuous.tendsto _).comp ht
  exact (((read w x).continuous.tendsto _).comp he).congr fun j => D.read_vectorDerivative _ _ _ _

theorem layer_of_tendsto (h : Space P.menu.A) (k : ℕ) (y : Table P.menu.A k) :
    D.derivativeLimit u h k y =
      w.value^k * layer a (fun x => read w x (D.derivativeLimit u h)) k y := by
  have he : Tendsto (fun j => D.vectorDerivative j u h) atTop (𝓝 (D.derivativeLimit u h)) :=
    ((ContinuousLinearMap.apply ℝ (Space P.menu.A) h).continuous.tendsto _).comp ht
  have hc : Continuous (fun f : Space P.menu.A => f k y) :=
    (continuous_apply y).comp (lp.lipschitzWith_one_eval ∞ k).continuous
  have hL := (layer_continuous a w k y).tendsto (D.derivativeLimit u h)
  refine tendsto_nhds_unique ((hc.tendsto _).comp he) (((hL.comp he).const_mul _).congr ?_)
  intro j
  simp only [Function.comp_def,D.read_vectorDerivative,D.vectorDerivative_apply]

end UniqueCFT.Report.Radial.Step
end
