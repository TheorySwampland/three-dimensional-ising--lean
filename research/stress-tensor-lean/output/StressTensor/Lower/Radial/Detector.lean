module

public import StressTensor.Lower.Radial.Recover
public import StressTensor.Probe.Detection.Basic
import UniqueCFT.Analysis.HarmonicProfile

/-! Recover a separated detector, in physical field units, by testing the
original affine response on radial windows. No Ward identity, gradient
representation or regularity on other support sets is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology Pointwise

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ c δ ρ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (Q : Native.Shape hμ)
    (V : Point 2 → ℝ → Ambient μ) {S : Ward.Reading} {f : Fin 2 → RealTest}
    {H : Point 2 → Tensor} {K : Set (Point 2)} {N : ℕ} {j : Unit.Channel}

theorem positive_at
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S c) (hs : PairSimilarity Δ S)
    (hf : IsCompactFamily f) (hp : ∀ i x, 0 ≤ f i x)
    (hd : Disjoint (tsupport ⇑(f 0)) (tsupport ⇑(f 1)))
    (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0)
    (hρ : 0 < ρ) (hc : Clear H f ρ)
    (ho : Local (fun H => S 2 H f) K N) (hK : IsCompact K)
    (hδ : 0 < δ) (hk : tsupport H + closedBall 0 δ ⊆ K) :
    S 2 H f = c^2 * ∫ x, Window.response ((Q.point hcf).data V).stress H f ρ x := by
  let hm := Magnetic.of_tangent hμ hcf
  have hl := (exterior hcf Q.window V hm hf hH hρ hc).const_mul (c^2)
  simp only [Fin.prod_univ_two] at hl
  apply tendsto_nhds_unique (ho.tendsto hK hH ht hδ hk)
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)]
    with r hr hr'
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport H
  · have he (i : Fin 2) : tsupport ⇑(f i) ⊆ outsideAt x r := fun y hy =>
      (show r < ρ from hr').trans ((hc x hx i y hy).trans_le
        (UniqueCFT.norm_le_euclidean_radius _))
    have hm' : Remote x r (f 0) (f 1) :=
      ⟨hf 0,hf 1,hp 0,hp 1,he 0,he 1,hd⟩
    have hpair : ![f 0,f 1] = f := by
      funext i
      fin_cases i <;> rfl
    have hh := scaled_pair hcf Q hu hs hr hm' (H x) (hH.2.1 x)
    rw [hpair] at hh
    exact hh.symm
  have hz : Bump.tensor r x (H x) = 0 := by
    funext y
    rw [Bump.tensor_apply,image_eq_zero_of_notMem_tsupport hx,smul_zero]
    rfl
  have hzero : S 2 0 f = 0 := ho.zero
  rw [hz,hzero,sample,image_eq_zero_of_notMem_tsupport hx,map_zero,map_zero,inner_zero_left,mul_zero]

theorem polarization_trace (j : Unit.Channel) : j.polarization.trace = 0 := by
  cases j
  · exact Measurement.shear_trace
  norm_num [Unit.Channel.polarization,Measurement.symmetricProbe,Matrix.trace,
    Fin.sum_univ_three,Matrix.single_apply]

theorem detector_at
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S c) (hs : PairSimilarity Δ S)
    (B : Probe.Detector ((Q.point hcf).data V).stress j)
    (hp : ∀ i x, 0 ≤ B.f i x)
    (hd : Disjoint (tsupport ⇑(B.f 0)) (tsupport ⇑(B.f 1)))
    (ho : Local (fun H => S 2 H B.f) K N) (hK : IsCompact K)
    (hδ : 0 < δ) (hk : tsupport B.H + closedBall 0 δ ⊆ K) :
    S 2 B.H B.f = c^2 * B.value := by
  refine positive_at hcf Q V hu hs B.family hp hd B.test ?_ (by norm_num : 0 < (1:ℝ)/4)
    B.clear ho hK hδ hk
  intro x
  rw [Probe.Detector.H,Matrix.trace_smul,polarization_trace,smul_zero]

theorem detector_support {Y : Insertion μ} (B : Probe.Detector Y j) :
    tsupport B.H + closedBall 0 (1/8) ⊆ closedBall 0 (1/4) := by
  intro x hx
  obtain ⟨y,hy,t,ht,rfl⟩ := Set.mem_add.mp hx
  have hh := B.inner y (tsupport_smul_subset_left ⇑B.ρ (fun _ => j.polarization) hy)
  rw [mem_closedBall,dist_zero_right] at ht ⊢
  exact (norm_add_le y t).trans (by linarith only [hh,ht])

theorem detector
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S c) (hs : PairSimilarity Δ S)
    (B : Probe.Detector ((Q.point hcf).data V).stress j)
    (hp : ∀ i x, 0 ≤ B.f i x)
    (hd : Disjoint (tsupport ⇑(B.f 0)) (tsupport ⇑(B.f 1)))
    (ho : Local (fun H => S 2 H B.f) (closedBall 0 (1/4)) N) :
    S 2 B.H B.f = c^2 * B.value :=
  detector_at hcf Q V hu hs B hp hd ho (isCompact_closedBall _ _)
    (by norm_num : 0 < (1:ℝ)/8) (detector_support B)

end StressTensor.Lower.Radial
end
