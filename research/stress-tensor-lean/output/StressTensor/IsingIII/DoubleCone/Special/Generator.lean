module

public import StressTensor.IsingIII.DoubleCone.Special.Skew
public import StressTensor.IsingIII.MagneticFlow.Translation

/-! Global strong differentiation at the origin. A single total family
of translated wedge words probes the generator of the fixed unitary group. -/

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

def group (i : Fin 3) : OneParameterUnitaryGroup (GNS.space R) := groupAt hσ i 1 0

theorem group_apply (i : Fin 3) (t : ℝ) (x : GNS.space R) :
    (group hσ i).U t x = (chartUnitary hσ 1 0).symm
      ((GNS.timeGroup R (direction i)).U t (chartUnitary hσ 1 0 x)) := by
  rw [group, groupAt_apply, inv_one, one_smul]

theorem chart_one (x : GNS.space R) :
    chartUnitary hσ 1 0 x = Vh hσ (GNS.translationUnitary R ex x) := by
  have hd : Diamond.dilationUnitary hσ.2.1.reconstruction hσ.2.2.1.1 1 x = x := by
    change (Diamond.scaleGroup hσ.2.1.reconstruction hσ.2.2.1.1).U (Real.log 1) x = x
    rw [Real.log_one, OneParameterUnitaryGroup.zero, one_apply_eq_self]
  rw [chartUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hd, displacement, zero_smul, smul_zero, sub_zero]

theorem pull_state {s : List RealTest} (hs : LocalWord wedge s) :
    ∃ n, ∃ F : Fin n → RealTest, (∀ j, Window.Local (region 1 0) (F j)) ∧
      (chartUnitary hσ 1 0).symm (GNS.vector R s) = state R F := by
  let v := s.map (magneticPull Δ)
  let w := v.map (GNS.shift (-ex))
  have hv : LocalWord cone v := pull_word Δ hs
  have hw : LocalWord (region 1 0) w := hv.shift (fun y hy => by
    change position 1 0 (y + -ex) ∈ cone
    simpa only [position_eq, zero_smul, sub_zero, one_smul, neg_add_cancel_right] using hy)
  refine ⟨w.length,w.get,fun j => hw _ (List.get_mem w j),?_⟩
  rw [state,List.ofFn_get,LinearIsometryEquiv.symm_apply_eq,chart_one]
  have hw' : GNS.vector R w = (GNS.translationUnitary R ex).symm (GNS.vector R v) :=
    (GNS.translation_vector R (-ex) v).symm
  rw [hw', LinearIsometryEquiv.apply_symm_apply]
  exact ((Vh_words hσ).pullback hs).symm

theorem derivative (i : Fin 3) (hf : IsCompactFamily F) :
    HasDerivAt (fun t => (group hσ i).U t (state R F)) (response R Δ i 0 F hf) 0 := by
  obtain ⟨O,ho,hn,δ,hδ,ht⟩ := MagneticFlow.translation_orbits R (direction i) wedge
    isOpen_wedge wedge_nonempty
  let W := chartUnitary hσ 1 0
  let D : Set (GNS.space R) :=
    {p | ∃ v, LocalWord O v ∧ p = W.symm (GNS.vector R v)}
  refine derivative_of_total_pairing (group hσ i) (D := D) ?_ ⟨δ,hδ,?_⟩
  · intro x hx
    apply W.injective
    rw [map_zero]
    apply (Wick.actualPair hσ.2.1.reconstruction).zero_of_local_orthogonal ho hn
    intro v hv
    have he := W.inner_map_map x (W.symm (GNS.vector R v))
    rw [W.apply_symm_apply] at he
    exact he.trans (hx _ ⟨v,hv,rfl⟩)
  rintro _ ⟨v,hv,rfl⟩ t hδt
  obtain ⟨u,hu,he⟩ := ht v hv t hδt
  obtain ⟨m,G,hg,hy⟩ := pull_state hσ hu
  rw [group_apply, show chartUnitary hσ 1 0 (W.symm (GNS.vector R v)) = _ from
    W.apply_symm_apply _, he, hy]
  exact ⟨_, (mem_generatorGraph _ _ _).mpr (local_derivative hσ one_pos i hg),
    skew hσ i (F := G) (fun j => (hg j).1) hf⟩

theorem magnetic (i : Fin 3) (n : ℕ) (F : Fin n → RealTest) (hf : IsCompactFamily F) :
    ∃ d : Fin n → RealTest,
      (∀ j x, d j x = (Δ - 3) * Ward.weight (Fin.natAdd 7 i) x * F j x -
        fderiv ℝ (F j) x (Ward.velocity (Fin.natAdd 7 i) x)) ∧
      HasDerivAt (fun t => (group hσ i).U t (GNS.vector R (List.ofFn F)))
        (∑ j, GNS.vector R (List.ofFn (Function.update F j (d j)))) 0 := by
  refine ⟨fun j => tangent Δ i 0 (F j) (hf j), ?_, derivative hσ i hf⟩
  intro j x
  rw [tangent_apply, variation, density_zero, field_zero]

#check @group
#print axioms group
#check @group_apply
#print axioms group_apply
#check @chart_one
#print axioms chart_one
#check @pull_state
#print axioms pull_state
#check @derivative
#print axioms derivative
#check @magnetic
#print axioms magnetic

end StressTensor.IsingIII.DoubleCone.Special
end
