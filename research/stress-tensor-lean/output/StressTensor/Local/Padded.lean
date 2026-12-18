module

public import StressTensor.Local.Schedule
public import StressTensor.Local.Grid.Along
public import StressTensor.Local.Remote.Report

/-! A physical report can occupy only a subset of the frozen outer
box. The remaining coordinates are pure independent noise. This also
handles a moving inner box and a moving deterministic mask. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Schedule

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (signal prior strength)
open Grid (Box siteLift StableAlong)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {M L : ℕ} {s : ℕ → ℕ}
    {m : ℕ → Finset Site} {A : Set (Point 2)}

theorem along {I : ℕ → Finset Site} (hI : Grid.Stable I) (hs : Tendsto s atTop atTop) :
    ∃ B : Set (Point 2), StableAlong s (I ∘ s) B := by
  obtain ⟨B,hB⟩ := hI
  exact ⟨B,hB.mono fun _ h => hs.eventually h⟩

theorem masked_cauchy (h : IsMagneticCFTLimit ν z μ R Δ) (L : ℕ)
    (hs : Tendsto s atTop atTop) (hm : StableAlong s m A) :
    CauchyDensity (reference s L) (first s L) (last s L) (masked s L ν m) := by
  apply CauchyDensity.of_pair
  intro a b ha hb
  have h₁ := hm.comp ha
  have h₂ := hm.comp hb
  have he := Grid.lim_masked_along h L h₁ h₂ (hs.comp ha) (hs.comp hb)
    (fun n => left s L (a n) (b n)) (fun n => right s L (a n) (b n))
    (fun _ _ _ => rfl)
  simp only [masked, first, last, Mixture.density_readProjection]
  exact he

theorem masked_positive (ν : CriticalState) (L : ℕ) (s : ℕ → ℕ)
    (m : ℕ → Finset Site) (n : ℕ) (x : Space s L n) :
    0 < masked s L ν m n x :=
  density_pos _ _ (Affine.prior_nonneg ν _) (Affine.prior_total ν _) _

theorem masked_continuous (ν : CriticalState) (L : ℕ) (s : ℕ → ℕ)
    (m : ℕ → Finset Site) (n : ℕ) :
    Continuous (masked s L ν m n) := by
  unfold masked density Gaussian.kernel
  fun_prop

theorem masked_law (h : IsMagneticCFTLimit ν z μ R Δ) (L : ℕ)
    (hs : Tendsto s atTop atTop) (hm : StableAlong s m A) : Law s L (masked s L ν m) := by
  refine ⟨masked_continuous ν L s m,masked_positive ν L s m,?_,?_,masked_cauchy h L hs hm⟩
  · obtain ⟨B,_,hb⟩ := Grid.moments.{0} ν L (β := 16) (by norm_num)
    refine ⟨Real.sqrt B,?_⟩
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    apply l2_moment (masked_continuous ν L s m n).measurable
    rw [show ((8*2:ℕ) : ℝ) = 16 by norm_num]
    exact (hb (s n) hn (m n) (LinearIsometry.id (R := ℝ) (E := Space s L n))).1
  obtain ⟨B,_,hb⟩ := Grid.moments.{0} ν L (β := 8) (by norm_num)
  refine ⟨Real.sqrt B,?_⟩
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  apply l2_negative (masked_continuous ν L s m n).measurable
    (fun x => (masked_positive ν L s m n x).le)
  rw [show ((4*2:ℕ) : ℝ) = 8 by norm_num]
  exact (hb (s n) hn (m n) (LinearIsometry.id (R := ℝ) (E := Space s L n))).2

theorem padded_density {D T : Finset Site} (ν : CriticalState) (k : ℕ)
    (h : D ⊆ T) (y : Affine.Space T) :
    density (prior ν D) (signal D (strength ν k)) (readProjection (embed h) y) =
      density (prior ν T) (signal T (Grid.weight ν k D)) y := by
  rw [Mixture.density_readProjection, density_prior, density_prior]
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  simp only [Function.comp_apply, Affine.signal_read]
  apply congrArg (fun z => Gaussian.kernel z y)
  ext i
  by_cases hi : i.val ∈ D <;>
    simp [embed_apply,extension,Affine.rawSignal,Grid.weight,hi,strength]

theorem full_masked (ν : CriticalState) (hs : M ≤ L) (s : ℕ → ℕ) (n : ℕ)
    (y : Space s L n) :
    full ν M (s n) (readProjection (embed (box_subset (s n) hs)) y) =
      masked s L ν (fun j => Box (s j) M) n y :=
  padded_density ν _ _ _

theorem input_density (ν : CriticalState) (k : ℕ) (I : Finset Site) (M L : ℕ) :
    signal (Box k L) (Remote.visible (Box k M) I (strength ν k)) =
      signal (Box k L) (Grid.weight ν k (I ∪ (Box k L \ Box k M))) := by
  funext i
  ext j
  simp [signal, UniqueCFT.Transfer.record, Affine.rawSignal, Grid.weight,
    Remote.visible, strength]

end StressTensor.Local.Schedule
end
