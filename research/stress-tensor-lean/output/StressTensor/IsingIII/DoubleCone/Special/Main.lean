module

public import StressTensor.IsingIII.DoubleCone.Special.Support

/-! The three missing geometric groups in the ten-direction Ward basis.
They fix the original vacuum, have the prescribed strong derivative on every
compact magnetic word and carry small words inside any given open region. -/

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

open Deformation.Variation (Motion)
variable {v : Fin 3 → RealTest} {s t δ : ℝ}

open WardCharge.Observable.Local (generatorGraph mem_generatorGraph generatorGraph_iff_pairing
  orbit_derivative_at LocalOrbits)
open WardCharge.Observable.Flow (motion_add act_quotient act_support_preimage)
variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

theorem local_action (i : Fin 3) (ho : IsOpen O) (hx : x ∈ O) :
    ∃ V : Set (Point 2), IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ w, LocalWord V w → ∀ t : ℝ, |t| < δ →
        ∃ u, LocalWord O u ∧ (group hσ i).U t (GNS.vector R w) = GNS.vector R u := by
  obtain ⟨v,hv,hx'⟩ := cutoff i x
  obtain ⟨B⟩ := Deformation.Variation.exists_motion hv
  obtain ⟨V,hV,hVx,δ,hδ,hr,hs⟩ := buffer B (ho.inter isOpen_interior)
    (show x ∈ O ∩ agreement i v from ⟨hx,hx'⟩)
  refine ⟨V ∩ O,hV.inter ho,⟨hVx,hx⟩,Set.inter_subset_right,δ,hδ,?_⟩
  intro w hw t ht
  have hf (j : Fin w.length) : Window.Local V (w.get j) :=
    ⟨(hw _ (List.get_mem w j)).1, (hw _ (List.get_mem w j)).2.trans Set.inter_subset_left⟩
  let F (s : ℝ) (j : Fin w.length) := B.act Δ s (w.get j) (hf j).1
  have ha (s : ℝ) (h : |s| < δ) (j : Fin w.length) :
      Window.Local (O ∩ agreement i v) (F s j) := hs s h Δ _ (hf j)
  refine ⟨List.ofFn (F t), ?_, ?_⟩
  · intro g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    exact (ha t ht j).mono Set.inter_subset_left
  have he := follows hσ B hv i (F := w.get) (fun j => (hf j).1) hr
    (fun s h j => (ha s h j).mono Set.inter_subset_right) ht
  unfold state at he
  rw [List.ofFn_get] at he
  exact he

theorem local_orbits (i : Fin 3) (O : Set (Point 2)) (ho : IsOpen O) (hn : O.Nonempty) :
    LocalOrbits (group hσ i) O := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨V,hV,hVx,_,h⟩ := local_action hσ i ho hx
  exact ⟨V,hV,⟨x,hVx⟩,h⟩

theorem acts (i : Fin 3) :
    MagneticFlow.Acts R Δ (Fin.natAdd 7 i) (group hσ i) :=
  ⟨groupAt_vacuum hσ i 1 0, magnetic hσ i, local_orbits hσ i⟩

include hσ in
theorem geometric (i : Fin 3) :
    ∃ U : OneParameterUnitaryGroup (GNS.space R), MagneticFlow.Acts R Δ (Fin.natAdd 7 i) U :=
  ⟨group hσ i, acts hσ i⟩

#check @local_action
#print axioms local_action
#check @local_orbits
#print axioms local_orbits
#check @acts
#print axioms acts
#check @geometric
#print axioms geometric

end StressTensor.IsingIII.DoubleCone.Special
end
