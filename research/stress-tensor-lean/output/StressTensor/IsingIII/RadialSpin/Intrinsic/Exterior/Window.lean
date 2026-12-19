module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Density.Main

/-! Magnetic windows in the original field unit on the probe law. -/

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
    {n : ℕ} {Y : Config 2 n} {F : Ambient (Probe.law η p)}

include h ha in
theorem windowProduct_memLp (g : Fin n → RealTest) :
    MemLp (fun ω : TemperedField => ∏ i, Joint.probeScale η p * ω (g i))
      2 (Probe.law η p).toMeasure := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (UniqueCFT.field_product_memLp ((Probe.full h p).isSubsequentialScalingLimit ha)
    g).const_mul _

def windowProduct (g : Fin n → RealTest) : Ambient (Probe.law η p) :=
  (windowProduct_memLp h p ha g).toLp _

theorem windowProduct_ae (g : Fin n → RealTest) :
    windowProduct h p ha g =ᵐ[(Probe.law η p).toMeasure] fun ω =>
      ∏ i, Joint.probeScale η p * ω (g i) :=
  (windowProduct_memLp h p ha g).coeFn_toLp

theorem windowProduct_inner (g : Fin n → RealTest) (F : Ambient (Probe.law η p)) :
    ⟪windowProduct h p ha g, F⟫ =
      ∫ ω, F ω * ∏ i, Joint.probeScale η p * ω (g i) ∂(Probe.law η p).toMeasure := by
  rw [real_inner_comm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [windowProduct_ae h p ha g] with ω he
  rw [Real.inner_apply, he]

theorem windowProduct_local {g : Fin n → RealTest} {U : Set (Point 2)}
    (hc : ∀ i, HasCompactSupport ⇑(g i)) (hl : ∀ i, tsupport ⇑(g i) ⊆ U) :
    windowProduct h p ha g ∈ localSpace (Probe.law η p) U := by
  have hm : Measurable[UniqueCFT.Coupling.localField U] (fun ω : TemperedField =>
      ∏ i, Joint.probeScale η p * ω (g i)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      measurable_const.mul (UniqueCFT.Coupling.measurable_eval (hc i) (hl i))
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hm.stronglyMeasurable.aestronglyMeasurable.congr (windowProduct_ae h p ha g).symm)

/-- Testing every exterior configuration suffices for arbitrary exterior
L² observations of an interior reading. -/
theorem exterior_orthogonal (hF : F ∈ localSpace (Probe.law η p) (inside 1))
    (hz : ∀ (m : ℕ) (y : Config 2 m), Function.Injective y → (∀ i, 1 < radius (y i)) →
      ⟪(exterior h p ha y).val, F⟫ = 0) :
    ∀ G ∈ localSpace (Probe.law η p) (outside 1), ⟪F, G⟫ = 0 := by
  obtain ⟨_, _, hm, hb⟩ := Odd.magnet_facts h p ha
  refine Odd.Density.orthogonal_outside ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) hm hb hF ?_
  intro m y hi hy
  filter_upwards [exterior_pair_eventually h p ha hi hy hF] with s hs
  have he := hz m y hi hy
  rw [hs, real_inner_comm, exteriorProduct_inner] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero m (Probe.probeScale_pos h p).ne')

theorem exterior_total {u : Space (Probe.law η p)}
    (hz : ∀ (m : ℕ) (y : Config 2 m), Function.Injective y → (∀ i, 1 < radius (y i)) →
      ⟪exterior h p ha y, u⟫ = 0) : u = 0 :=
  (inner_self_eq_zero (𝕜 := ℝ)).mp (exterior_orthogonal h p ha
    (below_inside _ u.property) hz u.val (below_outside _ u.property))

theorem exterior_ext {u v : Space (Probe.law η p)}
    (he : ∀ (m : ℕ) (y : Config 2 m), Function.Injective y → (∀ i, 1 < radius (y i)) →
      ⟪exterior h p ha y, u⟫ = ⟪exterior h p ha y, v⟫) : u = v := by
  refine sub_eq_zero.mp (exterior_total h p ha fun m y hi hy => ?_)
  rw [inner_sub_right, he m y hi hy, sub_self]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
