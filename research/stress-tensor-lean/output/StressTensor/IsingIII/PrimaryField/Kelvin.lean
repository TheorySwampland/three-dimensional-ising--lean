module

public import StressTensor.IsingIII.PrimaryField.Magnet
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Basic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Shift.Product
public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Move
import Mathlib.Tactic.Linarith

/-! Reflect all exterior factors onto the interior by Kelvin inversion
in the same magnetic normalization. The equality holds for every
sufficiently small common radius, before any limiting operation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial UniqueCFT.Coupling
open RadialSpin.Odd.Density
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r s : ℝ} {n : ℕ} {Y : Config 2 n}

open UniqueCFT
open Shear.Element (point point_inside point_bounded)

section Magnetic

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {φ : TemperedField ≃ᵐ TemperedField} {m : Space μ}

theorem pull_product (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (hm : Mode hcf.1 Δ m) (Y : Config 2 n) (s : ℝ) :
    pull hp (magneticProduct hμ hcf.1 m hm Y s) =ᵐ[μ.toMeasure] fun ω =>
      ∏ i, pull hp (point hμ hcf.1 m (Y i) s) ω := by
  refine ((pull_ae hp _).trans (hp.quasiMeasurePreserving.ae_eq_comp
    (magneticProduct_ae hμ hcf.1 hm Y s))).trans ?_
  have he := ae_all_iff.mpr fun i => pull_ae hp (point hμ hcf.1 m (Y i) s)
  filter_upwards [he] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

theorem weighted_product (hm : Mode hcf.1 Δ m) (Y : Config 2 n) (s : ℝ) :
    weight Δ Y • magneticProduct hμ hcf.1 m hm (reflected Y) s =ᵐ[μ.toMeasure] fun ω =>
      ∏ i, (sqLength (Y i) ^ (-Δ) • point hμ hcf.1 m (reflected Y i) s : Ambient μ) ω := by
  have he := ae_all_iff.mpr fun i => Lp.coeFn_smul (sqLength (Y i) ^ (-Δ))
    (point hμ hcf.1 m (reflected Y i) s)
  filter_upwards [Lp.coeFn_smul (weight Δ Y)
    (magneticProduct hμ hcf.1 m hm (reflected Y) s), magneticProduct_ae hμ hcf.1 hm
      (reflected Y) s,he] with ω hw hx hω
  rw [hw]
  simp only [Pi.smul_apply, smul_eq_mul, hx, hω, Finset.prod_mul_distrib]
  rfl

theorem projected_kelvin (hm : Mode hcf.1 Δ m) (hv : ∀ x, reflect hμ x m = m)
    (hy : ∀ i, 1 < radius (Y i)) (hs : 0 < s) (hs' : s ≤ 1/2)
    (hd : Packed (reflected Y) (2*s)) :
    (sphere μ).orthogonalProjectionOnto (magneticProduct hμ hcf.1 m hm Y s) =
      weight Δ Y • (sphere μ).orthogonalProjectionOnto
        (magneticProduct hμ hcf.1 m hm (reflected Y) s) := by
  obtain ⟨φ,he,hp,hφ⟩ := Kelvin.sample hμ hcf
  have ht (F : Ambient μ) : (sphere μ).orthogonalProjectionOnto (pull hp F) =
      (sphere μ).orthogonalProjectionOnto F :=
    Subtype.ext (pull_project hμ hp hφ F)
  rw [← ht, ← map_smul]
  refine projection_exchange hd (fun i => (point_bounded hμ hcf.1 hm (Y i) s).pull hp)
    (fun i => (point_bounded hμ hcf.1 hm (reflected Y i) s).smul _)
    (fun i => reflected_local hμ hcf hp hφ (hy i) hs hs') ?_
    (pull_product hμ hcf hp hm Y s) (weighted_product hμ hcf hm Y s)
    (fun i => reflected_pair hμ hcf hp hφ he hm hv (hy i) hs hs')
  intro i
  apply Submodule.smul_mem
  exact localSpace_mono μ (show insideAt (reflected Y i) s ⊆ insideAt (reflected Y i) (2*s)
    from fun _ hx => lt_of_lt_of_le hx (by linarith : s ≤ 2*s))
      (point_inside hμ hcf.1 m (reflected Y i) hs)

end Magnetic

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open RadialSpin.Intrinsic

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scLaw" => Probe.scale h p
local notation "law" => Probe.law η p

theorem exterior_kelvin (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      exterior h p ha Y = weight Δ Y • (sphere law).orthogonalProjectionOnto
        (exteriorProduct h p ha (reflected Y) s) ∧
      exteriorProduct h p ha (reflected Y) s ∈ localSpace law (inside 1) := by
  obtain ⟨_,hv,hm,_⟩ := RadialSpin.Odd.magnet_facts h p ha
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [exterior_eq_eventually h p ha hi hy, packed_small (reflected_injective hi)
    (reflected_inside hy), ht.eventually_le_const (half_pos one_pos), self_mem_nhdsWithin]
    with s he hd hs' hs
  change 0 < s at hs
  constructor
  · rw [he,exteriorProduct,exteriorProduct,map_smul,map_smul,
      projected_kelvin limLaw (Probe.conformal h p) hm hv hy hs hs' hd,smul_comm]
  refine exteriorProduct_local h p ha hs fun i => Set.Subset.trans ?_ (hd.inside i)
  exact fun _ hx => lt_of_lt_of_le hx (by linarith : s ≤ 2*s)

theorem place_product (c : Point 2) (Y : Config 2 n) (hr : 0 < r) (hs : 0 < s) :
    place limLaw scLaw c r (exteriorProduct h p ha Y s) =
      (r ^ Δ)^n • exteriorProduct h p ha (fun i => c + r • Y i) (r*s) := by
  rw [exteriorProduct,exteriorProduct,map_smul,place_apply,
    RadialSpin.Odd.move_magneticProduct limLaw scLaw _ Y _ hs,neg_neg,Real.exp_log hr,
    map_smul,shift_magneticProduct,smul_comm]

/-- A simultaneous formula without a quotient of the two Kelvin weights. -/
theorem transmit_exterior {Z : Config 2 n} (hi : Function.Injective Y)
    (hy : ∀ i, 1 < radius (Y i)) (hj : Function.Injective Z)
    (hz : ∀ i, 1 < radius (Z i)) {c : Point 2} (hr : 0 < r) (hc : r + radius c ≤ 1)
    (he : reflected Z = fun i => c + r • reflected Y i) :
    weight Δ Z • transmit limLaw scLaw c r (exterior h p ha Y) =
      (weight Δ Y * (r ^ Δ)^n) • exterior h p ha Z := by
  have ht : Tendsto (fun s : ℝ => r*s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.mono self_mem_nhdsWithin fun _ hs => mul_pos hr hs⟩
    simpa only [mul_zero] using
      ((show Continuous (fun s : ℝ => r*s) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨s,hu,hv,hs⟩ := ((exterior_kelvin h p ha hi hy).and
    ((ht.eventually (exterior_kelvin h p ha hj hz)).and self_mem_nhdsWithin)).exists
  rw [hu.1, map_smul, transmit_project limLaw (Probe.conformal h p) hr hc hu.2,
    place_product h p ha c _ hr hs, map_smul, hv.1, he, mul_smul,
    smul_comm (weight Δ Z) (weight Δ Y),smul_comm (weight Δ Z) ((r^Δ)^n)]

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.pull_product
#check @StressTensor.IsingIII.PrimaryField.weighted_product
#check @StressTensor.IsingIII.PrimaryField.projected_kelvin
#check @StressTensor.IsingIII.PrimaryField.exterior_kelvin
#check @StressTensor.IsingIII.PrimaryField.place_product
#check @StressTensor.IsingIII.PrimaryField.transmit_exterior

#print axioms StressTensor.IsingIII.PrimaryField.pull_product
#print axioms StressTensor.IsingIII.PrimaryField.weighted_product
#print axioms StressTensor.IsingIII.PrimaryField.projected_kelvin
#print axioms StressTensor.IsingIII.PrimaryField.exterior_kelvin
#print axioms StressTensor.IsingIII.PrimaryField.place_product
#print axioms StressTensor.IsingIII.PrimaryField.transmit_exterior
