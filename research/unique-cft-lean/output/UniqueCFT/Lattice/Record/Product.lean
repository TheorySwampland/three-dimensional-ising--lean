module

public import UniqueCFT.Lattice.Record.Factor
public import UniqueCFT.Lattice.Record.Odds
public import UniqueCFT.Entropy.Record.Product

/-!
# Product domination of a pinned plane state

All probabilities come from the free finite Ising cube. The two classical
background bounds are uniform in the pin pattern, in the spin records,
and in the number of allowed configurations. The first bound compares the
shell with the endpoints, the second compares the two local labels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Entropy Entropy.Mutual

variable {n : ℕ} {k U V M E F : Finset PlaneSite} {Z Y T : Finset ↥(box n)}
    {B : Screen M E Z Y} {D : Screen M F Z T} {C₁ C₂ : ℝ}

namespace Layout

variable (L : Layout n k U V M) (p : Pattern k)

theorem joint_eq_shellState (Z : Finset ↥(box n)) :
    finiteJoint (planePinnedLaw L.pins p) (planeBox n \ k) L.disjoint =
      shellState (fun i : Pattern M × Pattern Z => shellAmplitude L.pins p i.1 i.2
        (U := U) (V := V)) := by
  ext ⟨u, v⟩ ⟨u', v'⟩
  rw [L.finiteJoint_eq_shell p u v Z u' v', shellState_apply]

theorem middle_pos (m : Pattern M) : 0 < boxProb L.pins p (planeEvent n m) := by
  have h := L.recordMass_pos p (Z := ∅) (Finset.empty_subset _) (m, fun _ => true)
  refine lt_of_lt_of_le h ?_
  rw [← sum_recordMass_shell _ _ ∅]
  exact Finset.single_le_sum (f := fun z => recordMass L.pins p (m,z))
    (fun z _ => (L.recordMass_pos p (Finset.empty_subset _) (m,z)).le) (Finset.mem_univ _)

theorem productBound (hZ : Z ⊆ upper n) (A : ShellCut L B) (A' : ShellCut L.swap D)
    (hC : BackgroundBound Z L.ends C₁)
    (hD : BackgroundBound (B.support L) (D.support L.swap) C₂) :
    ProductBound (finiteJoint (planePinnedLaw L.pins p) (planeBox n \ k) L.disjoint)
      (C₁ * C₂) := by
  obtain ⟨fac⟩ := L.factors p hZ A A'
  rw [L.joint_eq_shellState p Z]
  refine productBound_shellState fac (zero_le_one.trans hC.1) (L.recordMass_pos p hZ)
    (sum_recordMass _ _ M Z) (L.middle_pos p) (sum_recordMass_shell _ _ Z)
    ?_ (B.label_bound D L p hD)
  intro m z
  exact amplitude_sq_bound (fun u v => L.table_pos p u v m)
    (fun u v => (L.shellMass_pos p m hZ z u v).le)
    (sum_shellMass_endpoints _ _ U V m z) (L.shell_bound p hC m z)

end Layout
end UniqueCFT.Record
end
