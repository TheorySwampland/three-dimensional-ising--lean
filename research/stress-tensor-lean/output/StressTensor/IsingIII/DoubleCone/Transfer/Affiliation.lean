module

public import StressTensor.IsingIII.DoubleCone.Transfer.Complex
public import StressTensor.IsingIII.DoubleCone.Stress

/-! Affiliation for complex nine-entry tests under simultaneous closed
graph transport. Single compact complex components are included by zero extension. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity
open RealTime (Source)
open RealTime.Schur (SymmetricGraph)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

variable {O P Q : Set (Point 2)} {D : Source hσ p ha} {M : RealTime.Unit.Model μ R p}

open RealTime (Index Smooth coordinate)
open RealTime.Oscillation (complexify)
open QFTInfra.WightmanAxiom (JointField IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (stressLabel)
open scoped SchwartzMap

variable {F : ComplexWindow}

def WindowAffiliation (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (O : Set (Point 2)) : Prop :=
  ∀ F : ComplexWindow, CompactWindow O F →
    IsAffiliated ((D.joint M).smearTensor stressLabel F) (Edge.localAlg R O)

theorem Transfer.pull_affiliation (S : Transfer D M O P) (hp : WindowAffiliation D M P) :
    WindowAffiliation D M O := by
  intro F hf
  obtain ⟨A,B,rfl⟩ := hf.split
  have hw := hp _ (complexTest_compact (S.tensor A) (S.tensor B))
  have he := (S.complex_graph A B).affiliated_conjugate S.algebra
  rw [Graph.affiliated_iff_preserves, Graph.affiliated_iff_preserves] at he
  exact ⟨smearOp_closable (D.joint_regular M) (S := stressLabel) (fun _ _ => rfl) _,
    he.mpr hw.2⟩

theorem Transfer.window_affiliation_iff (S : Transfer D M O P) :
    WindowAffiliation D M O ↔ WindowAffiliation D M P :=
  ⟨S.symm.pull_affiliation, S.pull_affiliation⟩

private def oneTest (v : Index) (u : 𝓢(Point 2, ℂ)) : ComplexWindow :=
  fun w => if w = v then u else 0

private theorem oneTest_compact (v : Index) {u : 𝓢(Point 2, ℂ)}
    (hu : HasCompactSupport ⇑u) (hs : tsupport ⇑u ⊆ O) :
    CompactWindow O (oneTest v u) := by
  intro w
  by_cases he : w = v
  · rw [oneTest, ite_eq_left he]
    exact ⟨hu,hs⟩
  rw [oneTest, ite_eq_right he]
  exact ⟨HasCompactSupport.zero, by change tsupport (0 : Point 2 → ℂ) ⊆ O
                                    rw [tsupport_zero]; exact Set.empty_subset _⟩

theorem WindowAffiliation.component (ho : WindowAffiliation D M O) (i j : Fin 3) :
    (D.joint M).AffiliatedOn (stressLabel i j) O (Edge.localAlg R O) := by
  intro u hu hs
  let J := D.joint M
  have he : J.smearTensor stressLabel (oneTest (i,j) u) = J.letterOp (stressLabel i j,u) := by
    refine LinearPMap.ext rfl ?_
    intro x hx _
    let ξ : J.domain := ⟨x,hx⟩
    refine (smearOp_apply (J := J) (S := stressLabel) (oneTest (i,j) u) ξ).trans ?_
    change (∑ k : Index, (J.act (stressLabel k.1 k.2) (oneTest (i,j) u k) ξ).val) =
      (J.act (stressLabel i j) u ξ).val
    rw [Finset.sum_eq_single (i,j)]
    · rw [oneTest, ite_eq_left rfl]
    · intro k _ hk
      rw [oneTest, ite_eq_right hk, map_zero, LinearMap.zero_apply, Submodule.coe_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [← he]
  exact ho _ (oneTest_compact (i,j) hu hs)

theorem WindowAffiliation.real (ho : WindowAffiliation D M O) (A : TensorTest O) :
    IsAffiliated (D.tensorOp M A.val) (Edge.localAlg R O) := by
  rw [← D.smear_real]
  refine ho _ fun k => ?_
  rw [HasCompactSupport, StarCore.magnetic_tsupport]
  exact A.property k

variable (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)

theorem wedge_affiliation : WindowAffiliation D M wedge := by
  intro F hf
  rw [← right_region] at hf ⊢
  exact D.smear_affiliated M F 1 0 hf

variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)

def Vh_transfer (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    Transfer D M cone wedge where
  U := Vh hσ
  scalar := scalarEquiv Δ
  tensor := tensorEquiv
  openSource := isOpen_cone
  source := ⟨0,zero_mem_cone⟩
  openTarget := isOpen_wedge
  target := wedge_nonempty
  words := Vh_words hσ
  stress := by
    intro A s hs
    rw [Vh_stress D M hℓ hT A s hs, Vh_words hσ s hs]

include hℓ hT in
theorem cone_affiliation : WindowAffiliation D M cone :=
  (Vh_transfer D M hℓ hT).pull_affiliation (wedge_affiliation D M)

#check @WindowAffiliation
#print axioms WindowAffiliation
#check @Transfer.pull_affiliation
#print axioms Transfer.pull_affiliation
#check @Transfer.window_affiliation_iff
#print axioms Transfer.window_affiliation_iff
#check @WindowAffiliation.component
#print axioms WindowAffiliation.component
#check @WindowAffiliation.real
#print axioms WindowAffiliation.real
#check @wedge_affiliation
#print axioms wedge_affiliation
#check @Vh_transfer
#print axioms Vh_transfer
#check @cone_affiliation
#print axioms cone_affiliation

end StressTensor.IsingIII.DoubleCone
end
