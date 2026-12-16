module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightman

/-! Decomposition of a compact real spacetime test under an arbitrary
open cover. The statement retains the assigned patch of each piece. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTModel.Ising3D Set

theorem split_test {O : Set (Point 2)} {f : RealTest}
    (hf : HasCompactSupport (⇑f)) (ho : tsupport (⇑f) ⊆ O)
    (V : O → Set (Point 2)) (hv : ∀ i, IsOpen (V i)) (hm : ∀ i, i.val ∈ V i) :
    ∃ (s : Finset O) (g : ↥s → RealTest),
      f = ∑ i, g i ∧ ∀ i, HasCompactSupport (⇑(g i)) ∧ tsupport (⇑(g i)) ⊆ V i.val := by
  classical
  obtain ⟨s,hs⟩ := hf.isCompact.elim_finite_subcover V hv
    (fun x hx => mem_iUnion.mpr ⟨⟨x,ho hx⟩,hm _⟩)
  have hcover : tsupport (⇑f) ⊆ ⋃ i : ↥s, V i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his,hx⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,his⟩,hx⟩
  obtain ⟨χ,_,hχ,h1⟩ := exists_finite_schwartz_partitionOfUnity_on_compact_openCover
    hf.isCompact (U := fun i : ↥s => V i.val) (fun i => hv _) hcover
  let a := fun i => SchwartzMap.postcompCLM Complex.reCLM (χ i)
  let g := fun i => SchwartzMap.smulLeftCLM ℝ (a i) f
  refine ⟨s,g,?_,fun i => ?_⟩
  · apply SchwartzMap.ext
    intro x
    let ev := (BoundedContinuousFunction.evalCLM ℝ x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Point 2) ℝ)
    change f x = ev (∑ i, g i)
    rw [map_sum]
    have he (i : ↥s) : ev (g i) = (χ i x).re * f x :=
      SchwartzMap.smulLeftCLM_apply_apply (a i).hasTemperateGrowth f x
    simp only [he, ← Finset.sum_mul, ← Complex.re_sum]
    by_cases hx : x ∈ tsupport (⇑f)
    · rw [h1 x hx, Complex.one_re, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · have h := SchwartzMap.tsupport_smulLeftCLM_subset (a i) f
    refine ⟨hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (h.trans inter_subset_left),?_⟩
    apply (h.trans inter_subset_right).trans
    apply Set.Subset.trans _ (hχ i)
    refine closure_mono fun x hx hz => hx ?_
    change (χ i x).re = 0
    rw [hz, Complex.zero_re]

end UniqueCFT.GNS.Spectrum.Edge
end
