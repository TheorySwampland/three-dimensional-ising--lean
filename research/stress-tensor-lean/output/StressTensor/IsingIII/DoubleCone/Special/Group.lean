module

public import StressTensor.IsingIII.DoubleCone.Special.Polynomial
public import StressTensor.IsingIII.DoubleCone.Special.Intertwine
public import StressTensor.IsingIII.WardCharge.Observable.Local.Orbit.Main

/-! The full one-parameter unitary group obtained by conjugating a
physical translation. All original spacetime directions use the same chart. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

open WardCharge.Observable.Local (generatorGraph mem_generatorGraph generatorGraph_iff_pairing
  derivative_of_total_pairing)
variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

def conjugated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : E ≃ₗᵢ[ℂ] E) (T : OneParameterUnitaryGroup E) : OneParameterUnitaryGroup E where
  U t := V.symm.conjStarAlgEquiv (T.U t)
  unitary_left t := by
    have he : star (T.U t) * T.U t = 1 := T.unitary_left t
    have hm := congrArg V.symm.conjStarAlgEquiv he
    rw [map_mul, map_star, map_one] at hm
    exact hm
  unitary_right t := by
    have he : T.U t * star (T.U t) = 1 := T.unitary_right t
    have hm := congrArg V.symm.conjStarAlgEquiv he
    rw [map_mul, map_star, map_one] at hm
    exact hm
  zero := by rw [T.zero, map_one]
  add s t := by
    have he : T.U (s+t) = T.U s * T.U t := T.add s t
    rw [he, map_mul]
    rfl
  continuous x := V.symm.continuous.comp (T.continuous (V x))

def chartUnitary (r a : ℝ) : GNS.space R ≃ₗᵢ[ℂ] GNS.space R :=
  ((Diamond.dilationUnitary hσ.2.1.reconstruction hσ.2.2.1.1 r).trans
    (GNS.translationUnitary R (displacement r a))).trans (Vh hσ)

def groupAt (i : Fin 3) (r a : ℝ) : OneParameterUnitaryGroup (GNS.space R) :=
  conjugated (chartUnitary hσ r a) (GNS.timeGroup R (r⁻¹ • direction i))

theorem groupAt_apply (i : Fin 3) (r a t : ℝ) (x : GNS.space R) :
    (groupAt hσ i r a).U t x = (chartUnitary hσ r a).symm
      ((GNS.timeGroup R (r⁻¹ • direction i)).U t (chartUnitary hσ r a x)) := rfl

theorem chart_vacuum (r a : ℝ) :
    chartUnitary hσ r a (GNS.vacuum R) = GNS.vacuum R := by
  rw [chartUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    Diamond.dilationUnitary_vacuum, GNS.translationUnitary_vacuum, Vh_vacuum]

theorem groupAt_vacuum (i : Fin 3) (r a t : ℝ) :
    (groupAt hσ i r a).U t (GNS.vacuum R) = GNS.vacuum R := by
  rw [groupAt_apply, chart_vacuum, GNS.timeGroup_vacuum]
  exact (chartUnitary hσ r a).symm_apply_eq.mpr (chart_vacuum hσ r a).symm

theorem chart_word (hr : 0 < r) (hf : ∀ j, Window.Local (region r a) (F j)) :
    chartUnitary hσ r a (state R F) = state R (push Δ r a ∘ F) := by
  have h₁ := Diamond.scaleGroup_vector hσ.2.1.reconstruction hσ.2.2.1.1
    (Real.log r) (List.ofFn F)
  change Diamond.dilationUnitary hσ.2.1.reconstruction hσ.2.2.1.1 r _ = _ at h₁
  rw [chartUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    state, h₁, GNS.translationUnitary_apply, GNS.translation_vector, List.map_map, List.map_ofFn]
  have hu : LocalWord cone (List.ofFn (moveTest Δ r a ∘ F)) := by
    intro u h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact moveTest_local Δ hr (hf j)
  change Vh hσ (GNS.vector R (List.ofFn (moveTest Δ r a ∘ F))) = _
  rw [Vh_words hσ _ hu, List.map_ofFn]
  rfl

#check @conjugated
#print axioms conjugated
#check @chartUnitary
#print axioms chartUnitary
#check @groupAt
#print axioms groupAt
#check @groupAt_apply
#print axioms groupAt_apply
#check @chart_vacuum
#print axioms chart_vacuum
#check @groupAt_vacuum
#print axioms groupAt_vacuum
#check @chart_word
#print axioms chart_word

end StressTensor.IsingIII.DoubleCone.Special
end
