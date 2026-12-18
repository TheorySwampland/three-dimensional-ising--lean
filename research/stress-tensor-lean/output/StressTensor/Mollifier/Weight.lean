module

public import StressTensor.Mollifier.Separated

/-! Scalar smooth weights against a fixed symmetric polarization.
An arbitrary compactly supported smooth weight, including a signed
weight, can be taken outside the reading of each radial tensor window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology Pointwise ContDiff

variable {A : Tensor} {f : Point 2 → ℝ} {L : (Point 2 → Tensor) → ℝ}
    {K : Set (Point 2)} {N : ℕ} {r δ : ℝ}

theorem weight_test (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsTensorTest (fun x => f x • A) :=
  ⟨hc.smul_right (f' := fun _ => A),fun _ => hA.smul _,
    fun _ _ => hf.mul contDiff_const⟩

theorem weight_support (A : Tensor) (f : Point 2 → ℝ) :
    tsupport (fun x => f x • A) ⊆ tsupport f :=
  closure_mono fun _ hx he => hx (by simp [he])

theorem smear_weight (φ : RealTest) (A : Tensor) (f : Point 2 → ℝ) :
    smear φ (fun x => f x • A) = fun x => smooth φ f x • A := by
  funext x
  ext i j
  change smooth φ (fun y => f y * A i j) x = smooth φ f x * A i j
  simp only [smooth_eq,← mul_assoc,integral_mul_const]

theorem Linear.scale (hL : Linear L) {H : Point 2 → Tensor}
    (hH : IsTensorTest H) (c : ℝ) : L (fun x => c • H x) = c * L H := by
  have hz : IsTensorTest 0 := ⟨HasCompactSupport.zero,fun _ => Matrix.isSymm_zero,
    fun _ _ => contDiff_const⟩
  have he : L 0 = 0 := by
    have h := hL H H hH hH 1
    simp only [one_smul,sub_self,one_mul] at h
    exact h
  simpa [he] using hL 0 H hz hH (-c)

theorem Order.weight (ho : Order L K N) (hL : Linear L) (hK : IsCompact K)
    (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hr : 0 < r) (hk : tsupport f + closedBall 0 (r / 2) ⊆ K) :
    Integrable (fun x => f x * L (Bump.tensor r x A)) volume ∧
      L (fun x => smooth (Bump.φ r) f x • A) = ∫ x, f x * L (Bump.tensor r x A) := by
  have ht := weight_test hA hf hc
  have h := Bump.exchange ho hL hK ht hr
    ((Set.add_subset_add (weight_support A f) Set.Subset.rfl).trans hk)
  have hw : (fun x => L (Bump.tensor r x (f x • A))) =
      (fun x => f x * L (Bump.tensor r x A)) := by
    funext x
    rw [← hL.scale (Bump.tensor_test hr x hA)]
    exact congrArg L (funext fun _ => smul_comm _ (f x) A)
  rwa [hw,smear_weight] at h

theorem Order.recover_weight (ho : Order L K N) (hL : Linear L) (hK : IsCompact K)
    (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hδ : 0 < δ) (hk : tsupport f + closedBall 0 δ ⊆ K) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x => f x * L (Bump.tensor r x A)) volume) ∧
    Tendsto (fun r => ∫ x, f x * L (Bump.tensor r x A))
      (𝓝[>] 0) (𝓝 (L (fun x => f x • A))) := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x => f x * L (Bump.tensor r x A)) volume ∧
      L (smear (Bump.φ r) (fun x => f x • A)) = ∫ x, f x * L (Bump.tensor r x A) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with r hr hb
    rw [smear_weight]
    exact ho.weight hL hK hA hf hc hr ((Set.add_subset_add Set.Subset.rfl
      (closedBall_subset_closedBall ((half_le_self (le_of_lt hr)).trans (le_of_lt hb)))).trans hk)
  exact ⟨he.mono fun _ h => h.1, (ho.bump hL (weight_test hA hf hc) hδ
    ((Set.add_subset_add (weight_support A f) Set.Subset.rfl).trans hk)).congr'
      (he.mono fun _ h => h.2)⟩

end StressTensor.Mollifier
end
