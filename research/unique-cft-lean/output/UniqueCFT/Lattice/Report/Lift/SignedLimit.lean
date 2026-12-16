module

public import UniqueCFT.Lattice.Report.Lift.BackLimit
public import UniqueCFT.Lattice.Report.Lift.SignedGap
public import UniqueCFT.Lattice.Report.Insertion.Bound
public import UniqueCFT.Lattice.Report.Projection.Summation

/-! Passing a signed insertion through the limiting reverse step.
Both observation formulas converge pointwise for every coarse table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    {μ : FieldLaw} {K : Kernel P.menu.A} {u : Space P.menu.A}
    {i : P.menu.I} {hn : 0 < n} {Δ : ℝ}

namespace Mixed

variable (hm : Mixed s W μ K) (h : Fixed P i μ n hn Δ K)
    (hy : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (x : Site → P.menu.A) (L : Projection.Signed P i) (k : Site)

include hm hy hu

theorem response_limit :
    Tendsto (fun j => finiteBack μ K D u (box j) x (Projection.response h L ∘ Projection.shift k))
      atTop (𝓝 (D.reverse u (Projection.response h L ∘ Projection.shift k) x)) := by
  obtain ⟨_,_,_,hK⟩ := h.support
  obtain ⟨_,hf⟩ := Projection.response_decay h L
  let v : Weight := ⟨21/20,by norm_num,by norm_num⟩
  have hr : v.value ^ 2 * Projection.ratio < 1 := by norm_num [v,Projection.ratio]
  exact hm.reverse_limit hK hy hu ((hf.boxBound hr).translated k) x

theorem signed_limit :
    Tendsto (fun j => signedBack μ K D u (box j) x L k) atTop
      (𝓝 (D.reverse u (Projection.response h L ∘ Projection.shift k) x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht := Metric.tendsto_nhds.mp (hm.response_limit h hy hu x L k) (ε/2) (half_pos he)
  filter_upwards [signed_approximation h D u L k (ε/2) (half_pos he),ht] with j hj hi
  apply (dist_triangle _ (finiteBack μ K D u (box j) x
    (Projection.response h L ∘ Projection.shift k)) _).trans_lt
  rw [Real.dist_eq _ (finiteBack _ _ _ _ _ _ _)]
  exact (add_lt_add (hj x) hi).trans_eq (add_halves ε)

end Mixed
end UniqueCFT.Report.Lift
end
