module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Window
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Continuity
import UniqueCFT.Conformal.Radial.ProductRadius

/-! Fixed-radius exterior products vary strongly in all their centers.
A product test integrates these representatives against interior readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {n : ℕ} {Y : Config 2 n} {F : Ambient (Probe.law η p)} {s : ℝ}

theorem exteriorProduct_continuous (n : ℕ) (s : ℝ) :
    Continuous (fun Y : Config 2 n => exteriorProduct h p ha Y s) := by
  let H := (Probe.full h p).isSubsequentialScalingLimit ha
  let B := fun i (Y : Config 2 n) =>
    Odd.insertAt H (Probe.scale h p) Δ (Odd.magnet h p) (Y i) s
  have hm := (Odd.magnet_facts h p ha).2.2.1
  obtain ⟨C, _, hC⟩ := Odd.insert_bound H (Probe.scale h p) hm s
  have hc (i : Fin n) : Continuous (B i) :=
    (Odd.insert_continuous H (Probe.scale h p) Δ (Odd.magnet h p) s).comp (continuous_apply i)
  have hp (S : Finset (Fin n)) :
      ∃ P : Config 2 n → Ambient (Probe.law η p), Continuous P ∧
        ∀ Y, P Y =ᵐ[(Probe.law η p).toMeasure] fun ω => ∏ i ∈ S, B i Y ω := by
    induction S using Finset.induction_on with
    | empty =>
      have ho : MemLp (fun _ : TemperedField => (1 : ℝ)) 2 (Probe.law η p).toMeasure :=
        memLp_const 1
      refine ⟨fun _ => ho.toLp _, continuous_const, fun _ => ?_⟩
      simpa only [Finset.prod_empty] using ho.coeFn_toLp
    | @insert i S hi ih =>
      obtain ⟨P, hP, he⟩ := ih
      refine ⟨fun Y => Joint.Probe.packet (μ := Probe.law η p) (B i Y) (P Y),
        Odd.packet_continuous (hc i) (fun Y => hC (Y i)) hP, fun Y => ?_⟩
      filter_upwards [Joint.Probe.packet_ae (μ := Probe.law η p) (F := B i Y)
        ⟨C, hC (Y i)⟩ (P Y), he Y] with ω hω hω'
      rw [hω, hω', Finset.prod_insert hi]
  obtain ⟨P, hP, he⟩ := hp Finset.univ
  refine (hP.const_smul ((Joint.probeScale η p)^n)).congr fun Y => ?_
  rw [exteriorProduct, Pi.smul_apply]
  apply congrArg ((Joint.probeScale η p)^n • ·)
  exact Lp.ext ((he Y).trans (Odd.Density.magneticProduct_ae H (Probe.scale h p) hm Y s).symm)

theorem window_average {g : Fin n → RealTest} (hs : 0 < s)
    (hc : ∀ i, HasCompactSupport ⇑(g i)) (hd : Color.Spaced g s)
    (ho : ∀ i, ∀ z ∈ tsupport ⇑(g i), 1 + s ≤ radius z)
    (hF : F ∈ localSpace (Probe.law η p) (inside 1)) :
    ⟪windowProduct h p ha g, F⟫ =
      ∫ y, UniqueCFT.productWeight g y * ⟪exteriorProduct h p ha y s, F⟫ := by
  have hl (i) (z : Point 2) (hz : z ∈ tsupport ⇑(g i)) :
      F ∈ localSpace (Probe.law η p) (outsideAt z s) := by
    refine localSpace_mono _ ?_ hF
    rw [← insideAt_zero]
    apply separated_ball
    rw [add_comm, sub_zero]
    exact ho i z hz
  obtain ⟨_, _, hm, hb⟩ := Odd.magnet_facts h p ha
  have he := Odd.Density.integral_eq ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.scale h p) hm hb hs hc hd hl
  rw [windowProduct_inner]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_left_comm (F _) ((Joint.probeScale η p)^n)]
  rw [integral_const_mul, he, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [UniqueCFT.productWeight]
  rw [real_inner_comm F, exteriorProduct_inner, mul_left_comm]
  rfl

theorem window_integrable {g : Fin n → RealTest} (hc : ∀ i, HasCompactSupport ⇑(g i))
    (s : ℝ) (F : Ambient (Probe.law η p)) :
    Integrable (fun y => UniqueCFT.productWeight g y * ⟪exteriorProduct h p ha y s, F⟫) volume := by
  have hw : HasCompactSupport (UniqueCFT.productWeight g) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi (fun i => (hc i).isCompact)) ?_
    intro y hy i _
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i
      (Finset.mem_univ _))
  exact ((UniqueCFT.continuous_productWeight g).mul
    ((exteriorProduct_continuous h p ha n s).inner (𝕜 := ℝ) continuous_const)
    ).integrable_of_hasCompactSupport hw.mul_right

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
