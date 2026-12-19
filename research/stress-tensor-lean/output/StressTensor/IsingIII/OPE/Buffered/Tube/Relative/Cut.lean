module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Vector

/-! A relative word at the right of a cut has the same scalar reading
as a relative insertion in the full vacuum word. Its weak edge can be
read directly on products of compact real tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTModel.Ising3D

/-- Joint Schwartz test associated with a real word. -/
def realTensor (f : Fin n → RealTest) : Test 2 n :=
  SchwartzMap.productTensor (fun j => JointField.complexify (f j))

theorem realTensor_apply (f : Fin n → RealTest) (x : Config 2 n) :
    realTensor f x = ∏ j, (f j (x j) : ℂ) :=
  SchwartzMap.productTensor_apply _ _

theorem realTensor_compact {f : Fin n → RealTest} (hf : ∀ j, HasCompactSupport ⇑(f j)) :
    HasCompactSupport ⇑(realTensor f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun j => (hf j).isCompact) ?_
  intro x hx
  rw [Set.mem_univ_pi]
  intro j
  change realTensor f x ≠ 0 at hx
  rw [realTensor_apply] at hx
  apply subset_tsupport
  exact fun he => (Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ j))
    (by rw [he, Complex.ofReal_zero])

/-- Any continuous linear reading can be moved inside the boundary integral. -/
theorem point_weak_boundary (V : Test 2 n →L[ℂ] H)
    (hs : ∀ u : H, HasFourierSupportInDualCone (ForwardConeFlat 2 n)
      ((innerSL ℂ u).comp (V.comp (test n)))) (L : H →L[ℂ] ℂ) :
    UniqueCFT.Tube.Boundary (fun z => L (point V z)) (fun f => L (V f)) := by
  have hL (u : ℂ) : HasFourierSupportInDualCone (ForwardConeFlat 2 n)
      ((innerSL ℂ u).comp ((L.comp V).comp (test n))) := by
    intro f hf
    have hz : V (test n f) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      exact hs _ f hf
    change ⟪u, L (V (test n f))⟫_ℂ = 0
    rw [hz, map_zero, inner_zero_right]
  refine ⟨point_differentiableOn (L.comp V), fun f hf η hη => ?_⟩
  change Tendsto (fun ε : ℝ => ∫ x, point (L.comp V) (approach x η ε) * f x)
    (𝓝[>] 0) (𝓝 ((L.comp V) f))
  simpa only [smul_eq_mul, mul_comm] using point_limit (L.comp V) hL f hf η hη

variable [CompleteSpace H] {Λ : Type*} {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hJ : J.IsRegular) (hW : J.Represents W) (hs : JointSpectralSupport W)

include hs in
theorem relative_vector_weak_limit (k : Fin m → Λ) (a : Λ)
    (b : Bool) (i : Fin m) (g : SchwartzMap (Point 2) ℂ) (L : H →L[ℂ] ℂ)
    (f : Fin m → RealTest) (hf : ∀ j, HasCompactSupport ⇑(f j))
    (η : Config 2 m) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 m,
      L (point (relativeVector (distribution hJ hW ((slot b i).insertNth a k)) b i g)
        (approach x η ε)) * ∏ j, (f j (x j) : ℂ)) (𝓝[>] 0)
      (𝓝 (L (distribution hJ hW ((slot b i).insertNth a k)
        (splitTest (slot b i) i (realTensor f) g)))) := by
  have hb := point_weak_boundary _ (relative_vector_support hJ hW hs k a b i g) L
  simpa only [realTensor_apply, relativeVector_apply] using
    hb.limit (realTensor f) (realTensor_compact hf) η hη

include hs in
theorem relative_point_inner (l : Fin n → Λ) (k : Fin m → Λ) (a : Λ)
    (b : Bool) (i : Fin m) (g : SchwartzMap (Point 2) ℂ)
    {z : Position n} {w : Position m} {c : Fin 3 → ℂ}
    (hz : z ∈ forwardTube 2 n) (hw : w ∈ forwardTube 2 m)
    (hc : splice z w c ∈ forwardTube 2 (n+m)) :
    ⟪point (distribution hJ hW l) z,
      point (relativeVector (distribution hJ hW ((slot b i).insertNth a k)) b i g) w⟫_ℂ =
    point (relative (W (n+m+1) ((slot b (Fin.natAdd n i)).insertNth a (pairLabels J l k)))
      b (Fin.natAdd n i) g) (splice z w c) :=
  point_inner (relative_vector_gram hJ hW l k a b i g)
    (relative_spectrum (joint_spectrum hs _ _) b (Fin.natAdd n i) g) hz hw hc

#check @realTensor
#print axioms realTensor
#check @realTensor_apply
#print axioms realTensor_apply
#check @realTensor_compact
#print axioms realTensor_compact
#check @point_weak_boundary
#print axioms point_weak_boundary
#check @relative_vector_weak_limit
#print axioms relative_vector_weak_limit
#check @relative_point_inner
#print axioms relative_point_inner

end StressTensor.IsingIII.OPE.Buffered.Tube
end
