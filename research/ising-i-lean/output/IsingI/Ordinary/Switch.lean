module

public import IsingI.Ordinary.Basic
public import IsingI.Wire.Basic
public import NonGaussianQFT.Current.VisitDeletion

/-! Switch both colors at a site of the target lying in the prescribed
component. Toggling that site in each source set interchanges the two
parity classes and leaves the disclosed component unchanged. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent
open Wire

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- The empty source contributes the positive vacuum mass. -/
theorem ordinaryDen_pos (D W : Finset V) :
    0 < ∑ S ∈ subs W 0, g.Z D (src S) := by
  have he : (∅ : Finset V) ∈ subs W 0 := by simp
  exact lt_of_lt_of_le (by simpa using g.Z_pos D : 0 < g.Z D (src ∅))
    (Finset.single_le_sum (f := fun S => g.Z D (src S)) (fun _ _ => g.Z_nonneg _ _) he)

namespace Ordinary

/-- The mass of one specified component in two fixed source sectors. -/
def recordMass (D : Finset V) (w : V) (K : Finset V) (p q : Source V) : ℝ :=
  g.two D p q (fun n m => if g.root w n m = K then 1 else 0)

/-- Sum independently over the two source sets of a given parity. -/
def parityMass (D : Finset V) (w : V) (K W : Finset V) (b : ZMod 2) (p : Source V) : ℝ :=
  ∑ S ∈ subs W b, ∑ R ∈ subs W b, recordMass g D w K (src S + p) (src R + p)

theorem parityMass_nonneg (D : Finset V) (w : V) (K W : Finset V) (b : ZMod 2) (p : Source V) :
    0 ≤ parityMass g D w K W b p := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
  dsimp only
  split <;> norm_num

variable {D K W : Finset V} {w y : V}

theorem sum_recordMass (hw : w ∈ D) (p q : Source V) :
    (∑ K ∈ D.powerset with w ∈ K, recordMass g D w K p q) = g.Z D p * g.Z D q := by
  simpa only [recordMass, mul_one, g.two_const_one] using
    (g.two_root_sum hw p q (fun _ => 1)).symm

theorem sum_parityMass (hw : w ∈ D) (W : Finset V) (b : ZMod 2) (p : Source V) :
    (∑ K ∈ D.powerset with w ∈ K, parityMass g D w K W b p) =
      (∑ S ∈ subs W b, g.Z D (src S + p)) ^ 2 := by
  unfold parityMass
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun R _ => sum_recordMass g hw _ _

/-- On a fixed component K containing y, the extra connectivity test
in the switching lemma is redundant. -/
theorem recordMass_switch (D : Finset V) (w : V) (hy : y ∈ K) (p q : Source V) :
    recordMass g D w K p q =
      recordMass g D w K (p + pair w y) (q + pair w y) := by
  classical
  let F (n m : State E) : ℝ := if g.root w n m = K then 1 else 0
  have hf : ∀ n m n' m', occupied n ∪ occupied m = occupied n' ∪ occupied m' →
      F n m = F n' m' := by
    intro n m n' m' he
    exact congrArg (fun U => if g.cluster U w = K then (1 : ℝ) else 0) he
  have h := g.two_switch D p q ∅ w y F (fun n m n' m' he _ _ => hf n m n' m' he)
  have he (n m : State E) :
      (if g.Linked ((occupied n ∪ occupied m) \ ∅) w y then F n m else 0) = F n m := by
    split
    · rfl
    · rename_i hn
      have hne : g.root w n m ≠ K := by
        intro hr
        apply hn
        rw [Finset.sdiff_empty, ← Graph.mem_cluster]
        exact (show y ∈ g.root w n m from hr.symm ▸ hy)
      simp [F, hne]
  simp only [he] at h
  exact h

/-- A hit admits a common switching site for every pair of source sets. -/
theorem parityMass_switch (D : Finset V) (w : V) (hh : ¬ Disjoint K W) :
    parityMass g D w K W 0 0 = parityMass g D w K W 1 (Current.vertex w) := by
  obtain ⟨y, hyK, hyW⟩ := Finset.not_disjoint_iff.mp hh
  let H (p q : Source V) := recordMass g D w K (p + Current.vertex w) (q + Current.vertex w)
  have he (p : Source V) : p + pair w y = p + Current.vertex y + Current.vertex w := by
    rw [pair, add_comm (Current.vertex w), add_assoc]
  calc
    _ = ∑ S ∈ subs W 0, ∑ R ∈ subs W 0,
        H (src S + Current.vertex y) (src R + Current.vertex y) := by
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun R _ => ?_
      simp only [H, add_zero, ← he]
      exact recordMass_switch g D w hyK _ _
    _ = ∑ S ∈ subs W 0, ∑ R ∈ subs W 1, H (src S + Current.vertex y) (src R) :=
      Finset.sum_congr rfl fun S _ => sum_toggle hyW (H (src S + Current.vertex y))
    _ = _ := sum_toggle hyW (fun p => ∑ R ∈ subs W 1, H p (src R))

end Ordinary
end IsingI.BoxHit
end
