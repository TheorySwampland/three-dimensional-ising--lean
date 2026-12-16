module

public import UniqueCFT.Lattice.PlaneBox
public import UniqueCFT.Lattice.ExternalField.Conditioning
public import IsingI.Harnack.Graph
import IsingI.Shell.Monotone
import NonzeroQFT.SelectionSymmetry

/-! Match the probabilities of three plane patterns with the pinned
finite-graph weights used in the exterior mixing estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Entropy
open QFTModel.Ising3D
open IsingI

variable {r : ℕ} {s t u : Finset PlaneSite}

/-- The oriented coupling representation counts each free Gibbs bond
once, including at the boundary of the cube. -/
theorem freeBoxWeight_mass (σ : BoxConfig r) :
    weight criticalBeta .free σ =
      ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.mass (Harnack.coupling (ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.graph (box r))) 0 σ := by
  have hf : weight criticalBeta .free σ =
      Real.exp (criticalBeta * ∑ x : ↥(box r), localSpin .free σ x.val *
        ∑ j : Fin 3, localSpin .free σ (x.val + Pi.single j 1)) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.weight_eq_exp_freeEnergyForward _ _
  rw [hf, Shell.coupling_eq, ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.mass, ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.hamiltonian]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  apply congrArg Real.exp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Wall.J, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : x.val + Pi.single j 1 ∈ box r
  · let y : ↥(box r) := ⟨_, hj⟩
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) ?_]
    · simp [y, localSpin, x.property, hj, ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn]
      rfl
    · intro z _ hz
      have hne : z.val ≠ x.val + Pi.single j 1 := fun h => hz (Subtype.ext h)
      simp [hne]
  · rw [Finset.sum_eq_zero]
    · simp [localSpin, hj]
    · intro y _
      have hne : y.val ≠ x.val + Pi.single j 1 := fun h => hj (h ▸ y.property)
      simp [hne]

/-- Label a finite set of plane sites by vertices of the Gibbs graph. -/
def planeBlockSite (hs : s ⊆ planeBox r) : ↥s ↪ ↥(box r) where
  toFun i := ⟨planeEmbed i, mem_planeBox.mp (hs i.prop)⟩
  inj' _ _ he := Subtype.ext (planeEmbed_injective (congrArg Subtype.val he))

def planeBlock (hs : s ⊆ planeBox r) : Finset ↥(box r) :=
  Finset.univ.map (planeBlockSite hs)

theorem mem_planeBlock_iff (hs : s ⊆ planeBox r) (i : ↥(box r)) :
    i ∈ planeBlock hs ↔ ∃ j : ↥s, planeEmbed j.val = i.val := by
  simp only [planeBlock, Finset.mem_map, Finset.mem_univ, true_and, Subtype.ext_iff]
  rfl

/-- The two label sets are equivalent, with no choices of ordering. -/
def planeBlockEquiv (hs : s ⊆ planeBox r) : ↥s ≃ ↥(planeBlock hs) :=
  Equiv.ofBijective (fun i => ⟨planeBlockSite hs i,
    Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩) (by
      refine ⟨fun i j h => (planeBlockSite hs).injective (congrArg Subtype.val h), ?_⟩
      intro i
      obtain ⟨j, hj⟩ := (mem_planeBlock_iff hs _).mp i.prop
      exact ⟨j, Subtype.ext (Subtype.ext hj)⟩)

/-- Relabel every slot of a pattern by its graph vertex. -/
def planeBlockPattern (hs : s ⊆ planeBox r) : Pattern s ≃ Pattern (planeBlock hs) :=
  (planeBlockEquiv hs).arrowCongr (Equiv.refl Bool)

theorem planeBlockPattern_iff (hs : s ⊆ planeBox r) (σ : BoxConfig r) (x : Pattern s) :
    (fun i : ↥(planeBlock hs) => σ i.val) = planeBlockPattern hs x ↔
      planeBoxRead σ ∈ cylinder x := by
  rw [← Equiv.symm_apply_eq]
  have he : (planeBlockPattern hs).symm (fun i => σ i.val) = readPattern s (planeBoxRead σ) := by
    funext i
    exact (planeBoxRead_of_mem σ (hs i.prop)).symm
  rw [he]
  rfl

private theorem univ_unique {α : Type*} (a b : Fintype α) :
    @Finset.univ α a = @Finset.univ α b := by
  rw [Subsingleton.elim a b]

/-- The unnormalized pinned table has the same normalizer for all
rows, columns, and conditioning patterns. -/
theorem planeBoxLaw_pinnedTable (hs : s ⊆ planeBox r) (ht : t ⊆ planeBox r)
    (hu : u ⊆ planeBox r) (z : Pattern u) (x : Pattern s) (w : Pattern t) :
    pinnedTable (planeBoxLaw r) s t z x w =
      Mixing.pinnedBlockWeight (Harnack.coupling (ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.graph (box r))) 0
        (planeBlock hs) (planeBlock ht) (planeBlock hu) (planeBlockPattern hu z)
        (planeBlockPattern hs x) (planeBlockPattern ht w) / freeBoxPartition r := by
  classical
  rw [pinnedTable, planeBoxLaw_apply r (((measurableSet_cylinder x).inter
    (measurableSet_cylinder z)).inter (measurableSet_cylinder w)),
    boxExpectation, Mixing.pinnedBlockWeight]
  apply congrArg (fun a : ℝ => a / freeBoxPartition r)
  refine Finset.sum_congr (univ_unique _ _) ?_
  intro σ _
  rw [Set.indicator_apply, freeBoxWeight_mass]
  simp only [Set.mem_inter_iff, Pi.one_apply, ite_mul, one_mul, zero_mul,
    planeBlockPattern_iff]
  exact if_congr (by tauto) rfl rfl

end UniqueCFT
end
