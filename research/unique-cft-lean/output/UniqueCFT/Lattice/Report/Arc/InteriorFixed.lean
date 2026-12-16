module

public import UniqueCFT.Lattice.Report.Arc.Far.Interior
public import UniqueCFT.Lattice.Report.Profile.Relabel
public import UniqueCFT.Lattice.Report.Spatial.CubeAction
public import UniqueCFT.Lattice.Report.Arc.Taper

/-! An invariant marked section and an invariant density give an
invariant interior reading under an origin-preserving relabeling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Spatial Rigidity.Profile
open scoped Classical TensorProduct

variable {A B H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H]

private theorem tensor_label (r : Relabel Y) (l : A →ₗ[ℝ] B) (u : Local A Y) :
    r.reading.baseChange B (l.rTensor _ u) = l.rTensor _ (r.reading.baseChange A u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a f => rw [LinearMap.rTensor_tmul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,LinearMap.rTensor_tmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

set_option synthInstance.maxHeartbeats 120000

theorem interior_fixed [FiniteDimensional ℝ B] (D : Differential A B)
    (M : Mark A H →ₗ[A] Local A Y) (u : Mark A H) (V : Local B Y)
    (χ : Site →₀ ℝ) (r : Relabel Y)
    (hχ : ∀ z, χ (r.site z) = χ z)
    (hM : r.reading.baseChange A (M u) = M u)
    (hV : r.reading.baseChange B V = V) :
    r.reading.baseChange B (interior D M u V χ) = interior D M u V χ := by
  rw [interior_apply,map_add,tensor_label,hM,prod_insertions,weigh_linear]
  apply congrArg (_ + ·)
  symm
  refine Finset.sum_bij (fun z _ => r.site z) (fun z hz => ?_)
    (fun _ _ _ _ he => r.site.injective he) (fun z hz => ?_) (fun z _ => ?_)
  · rwa [Finsupp.mem_support_iff,hχ,← Finsupp.mem_support_iff]
  · refine ⟨r.site.symm z,?_,Equiv.apply_symm_apply _ _⟩
    rw [Finsupp.mem_support_iff,← hχ (r.site.symm z),Equiv.apply_symm_apply]
    exact Finsupp.mem_support_iff.mp hz
  dsimp only
  rw [hχ,Profile.relabel_pair,tensor_label,hM,hV,Equiv.symm_apply_apply]

theorem taper_cube {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (g : Cube) (z : Site) :
    taper hn j 0 (g.site z) = taper hn j 0 z := by
  rw [taper_apply,taper_apply,add_zero,add_zero,radialCut,radialCut]
  apply congrArg Real.smoothTransition
  apply congrArg (4 - ·)
  refine Fintype.sum_equiv g.axis _ _ fun i => ?_
  simp only [Pi.smul_apply,smul_eq_mul,realPoint,Cube.site_apply]
  cases h : g.reverse i <;> simp [Cube.sign]

end UniqueCFT.Report.Arc.Far
end
