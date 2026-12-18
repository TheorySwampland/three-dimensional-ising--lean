module

public import StressTensor.Mollifier.Basic
public import StressTensor.Mollifier.Extension
public import Mathlib.Topology.ContinuousMap.Compact

/-! On one compact set a finite-order tensor reading factors through
the Banach space of its finitely many continuous derivatives. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff Pointwise

variable {H G : Point 2 → Tensor} {L : (Point 2 → Tensor) → ℝ}
    {K : Set (Point 2)} {N : ℕ}

theorem test_sub (hH : IsTensorTest H) (hG : IsTensorTest G) (c : ℝ) :
    IsTensorTest (fun x => H x - c • G x) :=
  ⟨hH.1.sub (hG.1.smul_left (f := fun _ => c)),
    fun x => (hH.2.1 x).sub ((hG.2.1 x).smul c),
    fun i j => (hH.2.2 i j).sub (contDiff_const.mul (hG.2.2 i j))⟩

theorem support_sub (hH : tsupport H ⊆ K) (hG : tsupport G ⊆ K) (c : ℝ) :
    tsupport (fun x => H x - c • G x) ⊆ K := by
  refine Set.Subset.trans (b := tsupport H ∪ tsupport G)
    (closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _)))
    (Set.union_subset hH hG)
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or] at h
  exact hx (by simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2])

abbrev Jet (K : Set (Point 2)) (N : ℕ) :=
  Fin 3 → Fin 3 → (n : Fin (N+1)) → C(K, Point 2 [×n.val]→L[ℝ] ℝ)

def jet (K : Set (Point 2)) (N : ℕ) (hH : IsTensorTest H) : Jet K N :=
  fun i j n => ⟨fun x => iteratedFDeriv ℝ n.val (fun y => H y i j) x.val,
    ((hH.2.2 i j).continuous_iteratedFDeriv (by simp)).comp continuous_subtypeVal⟩

theorem jet_sub (K : Set (Point 2)) (N : ℕ)
    (hH : IsTensorTest H) (hG : IsTensorTest G) (c : ℝ) :
    jet K N (test_sub hH hG c) = jet K N hH - c • jet K N hG := by
  funext i j n
  apply ContinuousMap.ext
  intro x
  let u := fun y => H y i j
  let v := fun y => G y i j
  change iteratedFDeriv ℝ n.val (u - c • v) x.val =
    iteratedFDeriv ℝ n.val u x.val - c • iteratedFDeriv ℝ n.val v x.val
  have hu : ContDiff ℝ n.val u := (hH.2.2 i j).of_le (by simp)
  have hv : ContDiff ℝ n.val v := (hG.2.2 i j).of_le (by simp)
  have hcv : ContDiff ℝ n.val (c • v) := contDiff_const.smul hv
  rw [iteratedFDeriv_sub_apply hu.contDiffAt hcv.contDiffAt,
    iteratedFDeriv_const_smul_apply hv.contDiffAt]

theorem jet_bound [CompactSpace K] (hH : IsTensorTest H) (hK : tsupport H ⊆ K)
    (i j : Fin 3) (n : ℕ) (hn : n ≤ N) (x : Point 2) :
    ‖iteratedFDeriv ℝ n (fun y => H y i j) x‖ ≤ ‖jet K N hH‖ := by
  by_cases hx : x ∈ K
  · let q : Fin (N+1) := ⟨n,by omega⟩
    exact ((jet K N hH i j q).norm_coe_le_norm ⟨x,hx⟩).trans
      ((norm_le_pi_norm (jet K N hH i j) q).trans
        ((norm_le_pi_norm (jet K N hH i) j).trans (norm_le_pi_norm (jet K N hH) i)))
  have hz : iteratedFDeriv ℝ n (fun y => H y i j) x = 0 := by
    by_contra h
    exact hx (hK (entry_support H i j (support_iteratedFDeriv_subset (𝕜 := ℝ) n h)))
  rw [hz,norm_zero]
  exact norm_nonneg _

theorem Order.represent [CompactSpace K] (ho : Order L K N) (hL : Linear L) :
    ∃ T : Jet K N →L[ℝ] ℝ, ∀ H, ∀ hH : IsTensorTest H, tsupport H ⊆ K →
      T (jet K N hH) = L H := by
  let A := {H : Point 2 → Tensor // IsTensorTest H ∧ tsupport H ⊆ K}
  let _ : Nonempty A := ⟨⟨0,⟨HasCompactSupport.zero,fun _ => Matrix.isSymm_zero,
    fun _ _ => contDiff_const⟩,by simp⟩⟩
  let J : A → Jet K N := fun a => jet K N a.property.1
  obtain ⟨C,_,hb⟩ := ho
  have he (a b : A) (c : ℝ) : ∃ d : A, J d = J a - c • J b ∧ L d = L a - c * L b :=
    ⟨⟨_,test_sub a.property.1 b.property.1 c,support_sub a.property.2 b.property.2 c⟩,
      jet_sub K N _ _ _,hL _ _ a.property.1 b.property.1 c⟩
  have hnorm (a : A) : |L a| ≤ C * ‖J a‖ :=
    hb _ a.property.1 a.property.2 _ (norm_nonneg _) (jet_bound a.property.1 a.property.2)
  obtain ⟨T,hT⟩ := extend J (fun a => L a) he hnorm
  exact ⟨T,fun H hH hK => hT ⟨H,hH,hK⟩⟩

end StressTensor.Mollifier
end
