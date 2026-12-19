module

public import StressTensor.IsingIII.FieldIdentity.Normalization.Charge
public import StressTensor.IsingIII.FieldIdentity.Normalization.Motion

/-! # Unit translation normalization fixes the real coefficient -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    {O : Set (Point 2)}

open StarCore (Magnetic magneticWord)
open WardCharge.Observable.Local (variation variation_apply magnetic_paired word_append)
variable {σ : Λ}

open WardCharge.Observable.Local (MagneticAction)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (IsTensorField LocallyRealAffiliated)

variable {V : JointDistribution 2 Λ}

/-- Unit translation action measured weakly on magnetic polynomials.
The charge windows themselves need only be compact eventually. -/
def UnitResponse {ι : Type*} (J : JointField 2 (GNS.space R) Λ) (σ : Λ)
    (S : JointField.TensorLabel 2 Λ) (O : Set (Point 2)) (l : Filter ι)
    (F : ι → ComplexWindow) : Prop :=
  ∀ v : List RealTest, LocalWord O v → ∀ u : List RealTest,
    Tendsto (fun i => ⟪GNS.vector R u, magneticResponse J σ S (F i) v⟫_ℂ) l
      (𝓝 ⟪GNS.vector R u, response R v⟫_ℂ)

theorem unitResponse_of_action {f : ComplexWindow}
    (ha : MagneticAction J σ O (GNS.timeGroup R (Radial.axis 1)) (charge J S f)) :
    UnitResponse J σ S O (atTop : Filter ℕ) (fun _ => f) := by
  intro v hv u
  have he : magneticResponse J σ S f v = response R v :=
    (ha v hv).unique (hasDerivAt_response R v)
  simp only [he]
  exact tendsto_const_nhds

theorem unit_coefficient (s : Candidate J S) (hm : Magnetic J σ) {r : ℝ}
    (hr : Detects h s.points (bT D M) (r : ℂ)) (ho : IsOpen O) (hn : O.Nonempty)
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ComplexWindow}
    (hf : ∀ᶠ i in l, ∀ k, HasCompactSupport ⇑(F i k))
    (hJ : UnitResponse J σ S O l F)
    (hD : UnitResponse (D.joint M) none stressLabel O l F) : r = 1 := by
  obtain ⟨v,hv,hne⟩ := response_ne D M ho hn
  have he : response R v = (r : ℂ) • response R v := by
    apply ext_inner_left ℂ
    refine (Wick.total_words R).induction
      (P := fun x => ⟪x, response R v⟫_ℂ = ⟪x, (r : ℂ) • response R v⟫_ℂ)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      ?_ (by rw [inner_zero_left, inner_zero_left])
      (fun _ _ ha hb => by rw [inner_add_left, inner_add_left, ha, hb])
      (fun _ _ ha => by rw [inner_smul_left, inner_smul_left, ha])
    intro u
    rw [inner_smul_right]
    apply tendsto_nhds_unique_of_eventuallyEq (hJ v hv u) ((hD v hv u).const_mul (r : ℂ))
    filter_upwards [hf] with i hi
    rw [response_ratio D M s hm hr hi v, inner_smul_right]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  exact smul_left_injective ℂ hne (he.symm.trans (one_smul ℂ _).symm)

/-- Equal unit charge in a single spatial direction fixes the scale
for every compact complex tensor smearing. -/
theorem normalized_of_limit (hY : IsTensorField J σ S Δ V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated J S (Edge.localAlg R)) (ho : IsOpen O) (hn : O.Nonempty)
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ComplexWindow}
    (hf : ∀ᶠ i in l, ∀ k, HasCompactSupport ⇑(F i k))
    (hJ : UnitResponse J σ S O l F)
    (hD : UnitResponse (D.joint M) none stressLabel O l F)
    {g : ComplexWindow} (hg : ∀ k, HasCompactSupport ⇑(g k)) :
    (J.smearTensor S g).closure = ((D.joint M).smearTensor stressLabel g).closure := by
  let s := candidate_of_local hY hm hl
  have hd := RadialSpin.Intrinsic.detects_of_inclusion D M (DoubleCone.Vh_local h).le
    Λ J σ S V hY hm hl s
  obtain ⟨r,hr,_⟩ := s.real_detection D M hd
  have hσ : Magnetic J σ := StarCore.magnetic_iff_scalar.mpr ⟨hY.scalar, hm⟩
  have he := unit_coefficient D M s hσ hr ho hn hf hJ hD
  have hc := s.closure_eq D M hr hg
  rw [he, Complex.ofReal_one, one_smul] at hc
  exact hc

theorem normalized_of_action (hY : IsTensorField J σ S Δ V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated J S (Edge.localAlg R)) (ho : IsOpen O) (hn : O.Nonempty)
    {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k))
    (hJ : MagneticAction J σ O (GNS.timeGroup R (Radial.axis 1)) (charge J S f))
    (hD : MagneticAction (D.joint M) none O (GNS.timeGroup R (Radial.axis 1))
      (charge (D.joint M) stressLabel f))
    {g : ComplexWindow} (hg : ∀ k, HasCompactSupport ⇑(g k)) :
    (J.smearTensor S g).closure = ((D.joint M).smearTensor stressLabel g).closure :=
  normalized_of_limit D M hY hm hl ho hn (Eventually.of_forall fun _ => hf)
    (unitResponse_of_action hJ) (unitResponse_of_action hD) hg

end StressTensor.IsingIII.FieldIdentity
