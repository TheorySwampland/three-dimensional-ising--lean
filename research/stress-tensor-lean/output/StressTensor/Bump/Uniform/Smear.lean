module

public import StressTensor.Bump.Uniform.Moving
public import StressTensor.Bump.Main
public import StressTensor.Mollifier.Derivative
public import StressTensor.Mollifier.Exchange

/-! Smoothing and the lattice limit can be taken at the same time.
The two rates are arbitrary. Only the original pointwise convergence
on one compact neighborhood of the test is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter MeasureTheory QFTInfra.Foundation Metric QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open StressTensor.Mollifier (smear window)
open scoped Topology Pointwise

variable {K : Set (Point 2)} {tf : Bool} {H : Window} {ψ : RealTest} {δ s : ℝ}

theorem smear_traceless (hH : IsTensorTest H) (ht : ∀ y, (H y).trace = 0)
    (hψ : IsUnitBumpAt ψ 0 s) (x : Point 2) : (smear ψ H x).trace = 0 := by
  have hi (i : Fin 3) : Integrable (fun t => ψ t * H (x - t) i i) volume :=
    Continuous.integrable_of_hasCompactSupport
      (ψ.continuous.mul ((hH.2.2 i i).continuous.comp (continuous_const.sub continuous_id)))
      hψ.hasCompactSupport.mul_right
  change (∑ i : Fin 3, ∫ t, ψ t * H (x - t) i i) = 0
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  change (∑ i, ψ t * H (x - t) i i) = 0
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (ht _)

theorem smear_test (hH : Test K tf H) (hψ : IsUnitBumpAt ψ 0 s)
    (hs : tsupport H + closedBall 0 s ⊆ K) : Test K tf (smear ψ H) :=
  ⟨Mollifier.smear_test hψ hH.smooth, (Mollifier.smear_support hψ hH.smooth.1).trans hs,
    fun ht => smear_traceless hH.smooth (hH.trace ht) hψ⟩

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {u : ι → RealTest}

theorem smear_jets (hH : IsTensorTest H) (hr : Tendsto r l (𝓝[>] 0))
    (hu : ∀ᶠ i in l, IsUnitBumpAt (u i) 0 (r i)) : JetLimit l (fun i => smear (u i) H) H := by
  intro N ε hε
  obtain ⟨d, hd, hb⟩ := Mollifier.smear_estimate hH N hε
  filter_upwards [hu, hr.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd))]
    with i hi hid
  intro j k n hn x
  have hs := Mollifier.smear_test hi hH
  simp only [Matrix.sub_apply]
  rw [fun_iteratedFDeriv_sub_apply
    ((hs.2.2 j k).contDiffAt.of_le (by simp)) ((hH.2.2 j k).contDiffAt.of_le (by simp))]
  exact hb _ (hi.mono (le_of_lt hid)) j k n hn x

variable {m : ℕ} {S : Reading} [l.IsCountablyGenerated] (ν : CriticalState)
    (z : ℝ → NormalizationFactor) (ℓ : ι → ℝ × ℝ) (a : ι → ℝ) (f : ι → Fin m → RealTest)

theorem lattice_smear (hK : IsCompact K) (h : ∀ᶠ i in l, 0 < a i ∧ IsCompactFamily (f i))
    (ht : ∀ F, Test K tf F →
      Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) F (f i)) l (𝓝 (S F)))
    (hH : Test K tf H) (hδ : 0 < δ) (hs : tsupport H + closedBall 0 δ ⊆ K)
    (hr : Tendsto r l (𝓝[>] 0)) (hu : ∀ᶠ i in l, IsUnitBumpAt (u i) 0 (r i)) :
    Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) (smear (u i) H) (f i)) l (𝓝 (S H)) := by
  refine lattice_moving ν z ℓ a f hK h ht ?_ hH (smear_jets hH.smooth hr hu)
  filter_upwards [hu, hr.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ))]
    with i hi hid
  exact smear_test hH (hi.mono (le_of_lt hid)) hs

theorem lattice_linear (ℓ : ℝ × ℝ) {a : ℝ} {f : Fin m → RealTest}
    (ha : 0 < a) (hf : IsCompactFamily f) :
    Mollifier.Linear (fun H => smearedMoment ν z ℓ a H f) := by
  intro H G hH hG
  exact (lattice_regular ν z ℓ (hH.1.isCompact.union hG.1.isCompact) ha hf).1
    H G hH hG Set.subset_union_left Set.subset_union_right

theorem lattice_windows (hK : IsCompact K) (h : ∀ᶠ i in l, 0 < a i ∧ IsCompactFamily (f i))
    (ht : ∀ F, Test K tf F →
      Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) F (f i)) l (𝓝 (S F)))
    (hH : Test K tf H) (hδ : 0 < δ) (hs : tsupport H + closedBall 0 δ ⊆ K)
    (hr : Tendsto r l (𝓝[>] 0)) :
    Tendsto (fun i => ∫ t, smearedMoment ν z (ℓ i) (a i) (window (φ (r i)) H t) (f i))
      l (𝓝 (S H)) := by
  have hu : ∀ᶠ i in l, IsUnitBumpAt (φ (r i)) 0 (r i) :=
    (hr.eventually self_mem_nhdsWithin).mono fun _ hi => unit hi
  refine (lattice_smear ν z ℓ a f hK h ht hH hδ hs hr hu).congr' ?_
  filter_upwards [h, hu, hr.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ))]
    with i hi hui hid
  exact ((lattice_regular ν z (ℓ i) hK hi.1 hi.2).2.exchange
    (lattice_linear ν z (ℓ i) hi.1 hi.2) hK hH.smooth (hui.mono (le_of_lt hid)) hs).2

end StressTensor.Bump.Uniform
end
