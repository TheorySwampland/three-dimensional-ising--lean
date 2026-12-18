module

public import StressTensor.Primary.Rotation.Linear
public import StressTensor.Local.Embedding.Along
public import StressTensor.Local.Grid.Double.Cauchy
public import StressTensor.Affine.Translation.Center

/-! All real lattice spacings at a fixed positive physical width.
The finite choices of offsets and reveal masks are made before the
subsequence extraction, so the resulting estimates are uniform. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

open StressTensor.Affine.Translation (Uncentered Small Along rawPair activeMask Active
  maskedScore maskedScore_l2 rawPair_integral magneticSample sampleScore constant_pair)
open StressTensor.Contact (physicalBox coarseSide_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ γ C h : ℝ} {A : Tensor} {m : ℕ}
    {f : Fin m → RealTest} {U V : ℝ → Site → Ward.Variation}

theorem uncentered_origin (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 0 < C)
    (hh : 0 < h) (f : Fin m → RealTest) (hA : Silent Δ A γ) :
    Along ν z f C h (fun _ _ => (velocity A 0,fun _ => γ)) := by
  intro a ha o j T
  obtain ⟨M,hM⟩ := exists_nat_gt (C/h)
  have hM' : 0 < M := by exact_mod_cast (div_pos hC hh).trans hM
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2,Eventually.of_forall ha.1⟩
  have hD : ∀ᶠ n in atTop, physicalBox C (a n) ⊆ Grid.Box (Translation.width h (a n)) M :=
    ht.eventually (Embedding.eventual_subset hh hC.le hM)
  obtain ⟨φ,hφ,y,_,S,_,ho,hsub,_,hT⟩ :=
    Embedding.extract (fun n => coarseSide_pos h (a n)⁻¹) hD o j T
  let b := a ∘ φ
  let s (n : ℕ) := Translation.width h (b n)
  let D (n : ℕ) := physicalBox C (b n)
  let Q (n : ℕ) := activeMask C h (b n) (o (φ n)).val (T (φ n))
  have hb : Tendsto b atTop (𝓝[>] 0) := ht.comp hφ.tendsto_atTop
  have hs : Tendsto s atTop atTop := (Translation.width_limit hh).comp hb
  have hw : Tendsto (fun n => b n * (s n:ℝ)) atTop (𝓝 h) :=
    (Embedding.coarse_mesh hh).comp hb
  have hf : Support.Fits s D (C/h) := Support.fits_physical hs hC hh hw
  have hd : Grid.StableAlong s D (Embedding.region C h) :=
    Embedding.stable_physical hb hs hh hC.le hw
  have hq : Grid.StableAlong s (fun n => (Q n).image Subtype.val)
      (Embedding.region C h ∩ Embedding.tiles y S) :=
    Embedding.stable_visible hb hs hh hC.le hw (o := fun n => (o (φ n)).val)
      ho (fun n => T (φ n)) hT
  have hu : ∀ n, D n ⊆ Grid.Box (s n) M := hsub
  exact ⟨φ,hφ,observed_zero hc hA hb hs hh hw hu hM' hM.le hf hd Q hq
    (Grid.Double.p_cauchy hc hu hs hd) (Grid.Double.q_cauchy (T := Q) hc hu hs hd hq) f⟩

theorem silent_small (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (hh : 0 < h) (hu : h < 1) (f : Fin m → RealTest) (hA : Silent Δ A γ) :
    Small ν z f C h (anchored A γ) :=
  anchored_small hc hC hh hu f A γ
    (uncentered_origin hc (zero_lt_one.trans_le hC) hh f hA).small

end StressTensor.Primary.Rotation
end
