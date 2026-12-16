module

public import UniqueCFT.Field.Ordered.Wedge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.RToESpectralSupport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceComponentKernel
import UniqueCFT.Field.Spectrum.Cone

/-! Tail momentum in the original particle coordinates. Duality of
the open time-increment cone puts every tail in the closed future
cone. The Fourier phase here has positive sign and no 2π. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open MeasureTheory OSReconstruction QFTInfra.Foundation QFTInfra.Foundation.Minkowski

variable {n m : ℕ}

def tailMomentum (p : Config 2 n) (i : Fin n) : Point 2 :=
  ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), p j

abbrev flatPoint (p : Fin (n * (2 + 1)) → ℝ) : Config 2 n :=
  (flattenCLEquivReal n (2 + 1)).symm p

theorem tailMomentum_flat (p : Fin (n * (2 + 1)) → ℝ) (i : Fin n) :
    tailMomentum (flatPoint p) i = section43RawCumulativeTailMomentumCLE 2 n p i := by
  funext j
  simp only [tailMomentum, Finset.sum_apply, Finset.sum_filter, flatPoint, flattenCLEquivReal_symm_apply,
    section43RawCumulativeTailMomentumCLE_apply, Fin.le_iff_val_le_val]

theorem tailMomentum_right (p : Fin ((m + n) * (2 + 1)) → ℝ) (i : Fin n) :
    tailMomentum (flatPoint (section43SplitRightFlat 2 m n p)) i =
      tailMomentum (flatPoint p) (Fin.natAdd m i) := by
  rw [tailMomentum_flat, tailMomentum_flat]
  funext j
  simp only [section43RawCumulativeTailMomentumCLE_apply, section43SplitRightFlat_apply]
  exact section43_splitRight_tail_sum_eq_full_tail (d := 2) (n := m) (r := n) p i j

theorem forward_of_diff (δ : Config 2 n) (hδ : ∀ i, InOpenForwardCone 2 (δ i)) :
    (section43DiffCoordRealCLE 2 n).symm δ ∈ ForwardConeAbs 2 n := by
  let x := (section43DiffCoordRealCLE 2 n).symm δ
  have hx : section43DiffCoordRealCLE 2 n x = δ :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  intro i
  have he : (fun j => x i j -
      (if _ : i.val = 0 then (0 : Point 2) else x ⟨i.val - 1, by omega⟩) j) = δ i := by
    refine Eq.trans ?_ (congrFun hx i)
    funext j
    rw [section43DiffCoordRealCLE_apply]
    split <;> simp
  exact (congrArg (InOpenForwardCone 2) he).mpr (hδ i)

theorem closedFuture_eq_forward : closedFutureCone 2 = ForwardMomentumCone 2 := by
  have he (x : Point 2) : square x = MinkowskiSpace.minkowskiNormSq 2 x := by
    rw [Spectrum.square_eq, MinkowskiSpace.minkowskiNormSq_decomp]
    simp [MinkowskiSpace.spatialNormSq]
  ext x
  simp only [closedFutureCone, ForwardMomentumCone, MinkowskiSpace.ClosedForwardLightCone,
    MinkowskiSpace.ForwardLightCone, MinkowskiSpace.IsCausal, MinkowskiSpace.timeComponent,
    Set.mem_ofPred_eq, he, and_comm]

theorem tailMomentum_dual {p : Fin (n * (2 + 1)) → ℝ}
    (hp : p ∈ DualConeFlat ((flattenCLEquivReal n (2 + 1)) '' ForwardConeAbs 2 n))
    (i : Fin n) : tailMomentum (flatPoint p) i ∈ closedFutureCone 2 := by
  let q := section43RawCumulativeTailMomentumCLE 2 n p
  let z := BHW.flattenCfgReal n 2 q
  have hz (k : Fin n) : osiiCanonicalFrequencyParticleBlock 2 n z k = q k := by
    funext j
    simp [osiiCanonicalFrequencyParticleBlock, z, BHW.flattenCfgReal]
  have hpos : z ∈ DualConeFlat (osiiReducedForwardFlatCone 2 n) := by
    intro y hy
    let δ := BHW.unflattenCfgReal n 2 y
    have hδ : ∀ k, InOpenForwardCone 2 (δ k) :=
      fun k => (inOpenForwardCone_iff (d := 2) _).mp (hy k)
    have h := hp _ ⟨_, forward_of_diff δ hδ, rfl⟩
    rw [section43DiffCoord_pairing_eq_rawCumulativeTail] at h
    rw [← BHW.flatten_unflatten_cfg_real n 2 y,
      osiiCanonicalFrequency_flatten_pairing (d := 2) (k := n)]
    simp only [hz]
    exact h
  rw [dualConeFlat_osiiReducedForwardFlatCone] at hpos
  rw [closedFuture_eq_forward, tailMomentum_flat]
  change q i ∈ ForwardMomentumCone 2
  rw [← hz i]
  exact hpos i

theorem dual_of_tailMomentum {p : Fin (n * (2 + 1)) → ℝ}
    (hp : ∀ i, tailMomentum (flatPoint p) i ∈ closedFutureCone 2) :
    p ∈ DualConeFlat ((flattenCLEquivReal n (2 + 1)) '' ForwardConeAbs 2 n) := by
  rintro _ ⟨x, hx, rfl⟩
  let δ := section43DiffCoordRealCLE 2 n x
  have he : (section43DiffCoordRealCLE 2 n).symm δ = x :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  have hδ (i : Fin n) : δ i ∈ closedFutureCone 2 := by
    have harg : δ i = fun j => x i j -
        (if _ : i.val = 0 then (0 : Point 2) else x ⟨i.val - 1, by omega⟩) j := by
      funext j
      unfold δ
      rw [section43DiffCoordRealCLE_apply]
      split <;> simp
    rw [closedFuture_eq_forward, harg]
    change MinkowskiSpace.minkowskiNormSq 2 _ ≤ 0 ∧ 0 ≤ _
    exact ⟨(hx i).2.le, (hx i).1.le⟩
  rw [← he, section43DiffCoord_pairing_eq_rawCumulativeTail]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← tailMomentum_flat]
  exact Spectrum.future_pair (hδ i) (hp i)

theorem physicsFourier_integral (ψ : Test 2 n) (p : Fin (n * (2 + 1)) → ℝ) :
    physicsFourierFlatCLM (_root_.flattenSchwartzNPoint (d := 2) ψ) p =
      ∫ x, ψ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, flatPoint p i j * x i j : ℝ) : ℂ)) := by
  rw [← physicsFourierFlatCLM_integral, integral_flatten_change_of_variables]
  apply integral_congr_ae
  filter_upwards with x
  rw [_root_.flattenSchwartzNPoint_apply, ContinuousLinearEquiv.symm_apply_apply, mul_comm]
  apply congrArg (ψ x * ·)
  apply congrArg Complex.exp
  apply congrArg (Complex.I * ·)
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [flattenCLEquivReal_apply, Equiv.symm_apply_apply, flatPoint,
    flattenCLEquivReal_symm_apply, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]

end UniqueCFT.GNS
end
