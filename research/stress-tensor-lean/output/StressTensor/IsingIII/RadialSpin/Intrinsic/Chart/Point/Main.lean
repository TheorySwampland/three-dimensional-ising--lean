module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Test
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Narrow.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Ordered.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Pinch

/-! The physical image of an exterior magnetic vector. The same raw
windows converge after projection to the sphere and after transport
to the plane. Each change in mass contributes one conformal factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

open Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.DoubleCone
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {n : ℕ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "probeModel" => RealTime.Unit.model h p

theorem physical_window (g : Fin n → RealTest) (hc : ∀ i, HasCompactSupport ⇑(g i))
    (hp : ∀ i, ex ∉ tsupport ⇑(g i)) :
    recordPull ℝ (physicalSample_preserving limitLaw (Probe.conformal h p))
        (windowProduct h p ha g) =
      windowProduct h p ha (fun i => kTest Δ (g i)) := by
  let hm := physicalSample_preserving limitLaw (Probe.conformal h p)
  apply Lp.ext
  refine ((recordPull_ae hm _).trans
    (hm.quasiMeasurePreserving.ae_eq_comp (windowProduct_ae h p ha g))).trans ?_
  refine EventuallyEq.trans ?_ (windowProduct_ae h p ha (fun i => kTest Δ (g i))).symm
  have ht : ∀ᵐ ω ∂(Probe.law η p).toMeasure, ∀ i,
      kSample Δ (inversion limitLaw (Probe.conformal h p)) ω (g i) = ω (kTest Δ (g i)) :=
    eventually_all.mpr fun i => kSample_test limitLaw (inversion_reads limitLaw (Probe.conformal h p))
      (Probe.scale h p) (hc i) (hp i)
  filter_upwards [ht] with ω hw
  exact Finset.prod_congr rfl fun i _ => congrArg (Joint.probeScale η p * ·) (hw i)

theorem toPhysical_window (g : Fin n → RealTest) (hc : ∀ i, HasCompactSupport ⇑(g i))
    (hp : ∀ i, ex ∉ tsupport ⇑(g i)) :
    (probeModel).identification limitLaw (toPhysical h p ha
        (embed ((sphere _).orthogonalProjectionOnto (windowProduct h p ha g)))) =
      (Wick.plane (Probe.law η p)).orthogonalProjectionOnto
        (complexVector (windowProduct h p ha (fun i => kTest Δ (g i)))) := by
  rw [toPhysical_project_embed, physical_window h p ha g hc hp]

variable {Y : Config 2 n} {f : Fin n → ℕ → RealTest}

theorem toPhysical_narrow (hy : ∀ i, 1 < radius (Y i))
    (hk : OPE.Buffered.Magnetic.Ordered (fun i => k (Kelvin.inv (Y i))))
    (hf : ∀ i, Joint.Pinches (Y i) (f i)) :
    Tendsto (fun j => (probeModel).identification limitLaw (toPhysical h p ha
      (embed ((sphere _).orthogonalProjectionOnto (windowProduct h p ha (fun i => f i j))))))
      atTop (𝓝 ((∏ i, euclideanScale (Y i) ^ Δ) • (probeModel).identification limitLaw
        (OPE.Buffered.Magnetic.vector h (fun i => k (Kelvin.inv (Y i)))))) := by
  let g := fun i j => kTest Δ (f i j)
  let c := fun i j => ∫ y, g i j y
  have hp (i : Fin n) : Y i ≠ ex := by
    intro he
    have ho := hy i
    rw [he, radius_ex] at ho
    exact lt_irrefl _ ho
  have hn (i : Fin n) : Y i ≠ 0 := by
    intro he
    have ho := hy i
    simp [he, radius] at ho
    exact (not_lt_of_ge zero_le_one) ho
  have hw (i : Fin n) : ∀ᶠ j in atTop,
      HasCompactSupport ⇑(f i j) ∧ ex ∉ tsupport ⇑(f i j) :=
    ((hf i 1 one_pos).mono fun _ hj => hj.hasCompactSupport).and (narrow_away (hp i) (hf i))
  have hs (i : Fin n) : ∀ᶠ j in atTop, tsupport ⇑(g i j) ⊆ k '' tsupport ⇑(f i j) :=
    (hw i).mono fun _ hj => kTest_support Δ hj.1 hj.2
  have he (i : Fin n) : ∀ᶠ j in atTop, ∀ y, y ≠ ex →
      g i j (k y) = euclideanScale y ^ (Δ-3) * f i j y :=
    (hw i).mono fun _ hj => kTest_k Δ hj.1 hj.2
  have hg (i : Fin n) : Joint.Pinches (k (Kelvin.inv (Y i)))
      (fun j => Wick.timeMirror.pull ((c i j)⁻¹ • g i j)) := by
    rw [k_inv (hn i) (hp i)]
    exact k_narrow Δ (hp i) (hf i) (hs i) (he i)
  have hc (i : Fin n) : Tendsto (c i) atTop (𝓝 (euclideanScale (Y i) ^ Δ)) :=
    k_mass_tendsto Δ (hp i) (hf i) (hs i) (he i)
  have hb (i : Fin n) : euclideanScale (Y i) ^ Δ ≠ 0 :=
    (Real.rpow_pos_of_pos (euclideanScale_pos (hp i)) _).ne'
  have ht := tendsto_ordered_plane_normalized h probeModel limitLaw hk g c hg hc hb
    (F := fun j => windowProduct h p ha (fun i => g i j))
    (Eventually.of_forall fun j => windowProduct_ae h p ha (fun i => g i j))
  refine ht.congr' ?_
  filter_upwards [eventually_all.mpr hw] with j hj
  exact (toPhysical_window h p ha (fun i => f i j) (fun i => (hj i).1) (fun i => (hj i).2)).symm

theorem toPhysical_exterior (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hk : OPE.Buffered.Magnetic.Ordered (fun i => k (Kelvin.inv (Y i)))) :
    toPhysical h p ha (embed (exterior h p ha Y)) = (∏ i, euclideanScale (Y i) ^ Δ) •
      OPE.Buffered.Magnetic.vector h (fun i => k (Kelvin.inv (Y i))) := by
  choose f hf using fun i => Shear.Fusion.exists_pinches (Y i)
  have h₁ := exterior_pinch_strong h p ha hi hy hf
  have h₂ := (embed.continuous.tendsto _).comp h₁
  have h₃ := ((toPhysical h p ha).continuous.tendsto _).comp h₂
  have h₄ := (((probeModel).identification limitLaw).continuous.tendsto _).comp h₃
  apply ((probeModel).identification limitLaw).injective
  have hreal (r : ℝ) (v : GNS.space R) :
      (probeModel).identification limitLaw (r • v) = r • (probeModel).identification limitLaw v :=
    (((probeModel).identification limitLaw).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).map_smul r v
  rw [hreal]
  exact tendsto_nhds_unique h₄ (toPhysical_narrow h p ha hy hk hf)

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
