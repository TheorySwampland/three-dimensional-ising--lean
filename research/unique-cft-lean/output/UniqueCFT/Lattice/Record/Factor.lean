module

public import UniqueCFT.Lattice.Record.Swap
public import UniqueCFT.Entropy.Record.Factor

/-!
# Normalized positive factors in the actual pinned box

Each endpoint vector depends only on the corresponding strip and upper
shell. The scalar coefficient can depend on the complete middle and
upper-shell record. The Gibbs Hamiltonian and probability table are not
additional hypotheses.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Entropy Entropy.Mutual

variable {n : ℕ} {k U V M E F : Finset PlaneSite} {Z Y T : Finset ↥(box n)}
    {B : Screen M E Z Y} {D : Screen M F Z T}

theorem shellAmplitude_swap (hk : k ⊆ planeBox n) (p : Pattern k)
    (m : Pattern M) (z : Pattern Z) (u : Pattern U) (v : Pattern V) :
    shellAmplitude hk p m z u v = shellAmplitude hk p m z v u := by
  have he : fullEvent n p u v m = fullEvent n p v u m := by
    rw [fullEvent, fullEvent, Set.inter_comm (planeEvent n u)]
  rw [shellAmplitude, shellAmplitude, planePinnedTable_weightSum, planePinnedTable_weightSum,
    shellMass, shellMass, he]

/-- The positive rank-one factorization of each shell amplitude, with
label-dependent unit vectors. -/
theorem Layout.factors (L : Layout n k U V M) (p : Pattern k)
    (hZ : Z ⊆ upper n) (A : ShellCut L B) (C : ShellCut L.swap D) :
    Nonempty (ShellFactors (fun i : Pattern M × Pattern Z => B.label i.1 i.2)
      (fun i => D.label i.1 i.2) (fun i (u : Pattern U) (v : Pattern V) =>
        shellAmplitude L.pins p i.1 i.2 u v)) := by
  apply exists_shellFactors
  · exact fun _ u v => L.shellAmplitude_pos p _ hZ _ u v
  · exact fun _ _ he => A.amplitude_switch hZ he p
  · intro i j he u u' v v'
    rw [shellAmplitude_swap L.pins p i.1 i.2 u v,
      shellAmplitude_swap L.pins p j.1 j.2 u' v',
      shellAmplitude_swap L.pins p i.1 i.2 u v',
      shellAmplitude_swap L.pins p j.1 j.2 u' v]
    exact C.amplitude_switch hZ he p v v' u u'

end UniqueCFT.Record
end
