module

public import UniqueCFT.Lattice.Report.Arc.Contact.Norm
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorMode
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! A linear projection defect that vanishes on a second representative
has vanishing propagated norm on the original one. The inverse transfer
on the marked source need not carry a previously chosen norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Filter
open Rigidity.Arc (inducedGroup inducedSpace)
open scoped TensorProduct Topology Classical

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A B Y H U : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {b : Null.Base A} {D : Differential A B}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {r : B ⊗[ℝ] Space Y} {V : Local B Y}
    {n : ℕ} {L : Local B Y →ₗ[B] Mark B H}

theorem interior_zero (hn : 2 ≤ n) (c : Null.Base B)
    (hp : D.project.toLinearMap.rTensor _ q = r) (hr : RegularEnergy w a r)
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a r, L F = 0)
    {M M' : Mark A U →ₗ[A] Local A Y}
    (hM : ∀ u, M' u - M u ∈ extended b w a q)
    (G K : Mark B H →ₗ[ℝ] Z)
    (he : ∀ u m, G (L (Far.interior D M' u V (taper hn m 0))) =
      K (L (Far.interior D M' u V (taper hn m 0))))
    (C : Z →L[ℝ] Z) (T : Module.End ℝ (Mark A U)) (d i j : ℕ) (x : Mark A U) :
    Tendsto (fun k : ℕ =>
      let X := Far.interior D M ((T^(k+i+j)) x) V (taper hn (k/(d+1)+i) 0)
      (C^(k+i+j)) (G (L X)) - (C^(k+i+j)) (K (L X))) atTop (𝓝 0) := by
  let _ := inducedGroup (Mark A U)
  let _ := inducedSpace (Mark A U)
  subst r
  have hv (u) : M u - M' u ∈ extended b w a q := by
    rw [← neg_sub]
    exact Submodule.neg_mem _ (hM u)
  have ht := interior_compare (D := D) (M := M) (M' := M') (L := L)
    hn c hr hV hL hz hv LinearMap.id (G-K) C (LinearMap.toContinuousLinearMap T) d i j x
  simpa only [LinearMap.id_apply,LinearMap.sub_apply,Far.power_apply,he,sub_self,map_zero,
    sub_zero,map_sub] using ht

end UniqueCFT.Report.Arc.Contact
end
