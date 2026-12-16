module

public import UniqueCFT.Lattice.Report.Arc.Control
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Passing both connected terms to the full posterior in every
coefficient and at each coarse table. The two absolutely convergent
series are kept separate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

namespace Posterior

open Filter
open scoped Topology

variable {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading b n Y}
    {D : Differential A B} {V : Local B Y}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

omit [FiniteDimensional ℝ A] in
theorem panel_limit
    (h₀ : Solved w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project))
    (F : Local A Y) (x e : Site → Y) (i : Site) :
    let R := reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project)
    RowLimit (fun j => panelTerm w a q T j x e D c F i)
      (eval x (limitPair R (D.project.toLinearMap.rTensor _ F) (D.fineScore c T i (x i)))) := by
  refine (h₀.connected_limit _ _ x e).congr ?_
  filter_upwards [eventually_ge_atTop (latticeRadius i)] with j hj
  have hi : i ∈ box j := mem_box_iff_latticeRadius_le.mpr hj
  rw [panelTerm,ite_eq_left hi]

theorem response_limit (hn : 0 < n) (h : Solved w a q T)
    (h₀ : Solved w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project))
    (hc : PairControl w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (F : Local A Y) (x : Site → Y) (l : B →ₗ[ℝ] ℝ) :
    let J := D.project.toLinearMap.rTensor _ F
    let R := reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project)
    l (eval x (D.dot.rTensor _ (reverse w a q T F) - R (D.dot.rTensor _ F))) =
      (∑' i, l (eval x (limitPair R J (shiftA B Y i V)))) +
      ∑' i, l (eval x (limitPair R J (D.fineScore c T i (x i)))) := by
  intro J R
  let e : Site → Y := fun _ => a
  obtain ⟨u,hu,hU⟩ := hc J V x e l
  obtain ⟨v,hv,hW⟩ := panel_control hn hc F x e l
  have hf := tendsto_tsum_of_dominated_convergence
    (f := fun j i => l (fineTerm w a q T j x e D c V F i))
    (g := fun i => l (eval x (limitPair R J (shiftA B Y i V)))) hu
    (fun i => h₀.connected_limit J _ x e l)
    (.of_forall fun j i => (Real.norm_eq_abs _).trans_le (hU j i))
  have hg := tendsto_tsum_of_dominated_convergence
    (f := fun j i => l (panelTerm w a q T j x e D c F i))
    (g := fun i => l (eval x (limitPair R J (D.fineScore c T i (x i))))) hv
    (fun i => panel_limit h₀ F x e i l)
    (.of_forall fun j i => (Real.norm_eq_abs _).trans_le (hW j i))
  rw [map_sub,Differential.eval_tensor,map_sub]
  refine tendsto_nhds_unique
    ((h.limit F x e (l.comp D.dot)).sub (h₀.limit (D.dot.rTensor _ F) x e l))
    ((hf.add hg).congr fun j => ?_)
  rw [←response_finite w a q T j x e D c V F hV l,map_sub]
  rfl

end Posterior

end UniqueCFT.Report.Arc
end
