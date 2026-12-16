module

public import UniqueCFT.Lattice.SignedPivot.Wire
public import UniqueCFT.Lattice.SignedPivot.Normalize
public import UniqueCFT.Lattice.Signed.Density
import Mathlib.Tactic.Positivity

/-! Free exhaustion of the four-terminal estimate. This module records
a sufficient condition, isolating the even current improvement from
the passage to signed tests and the removal of small denominators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Entropy Entropy.Transfer Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {U V : Finset Site} (u : Pattern U) (v : Pattern V)

open Filter IsingI.BoxHit Fusion
open UniqueCFT.Transfer (block mem_block blockPattern eventProb eventProb_pair tendsto_pair)
open scoped Topology

lemma Bound.limit {A : ℕ → Table} {B : Table} {ε : ℝ}
    (he : ∀ i j r, Tendsto (fun n => A n i j r) atTop (𝓝 (B i j r)))
    (h : ∀ᶠ n in atTop, Bound (A n) ε) : Bound B ε := by
  have hs (i j) : Tendsto (fun n => signed (A n) i j) atTop (𝓝 (signed B i j)) :=
    (he _ _ true).sub (he _ _ false)
  have hu (i j) : Tendsto (fun n => unsigned (A n) i j) atTop (𝓝 (unsigned B i j)) :=
    (he _ _ true).add (he _ _ false)
  exact le_of_tendsto_of_tendsto (((hs false false).mul (hs true true)).sub
    ((hs false true).mul (hs true false))).abs
    ((((hu false false).add (hu false true)).const_mul ε).mul
      ((hu false false).add (hu true false))) h

def Wired (n : ℕ) (u : Pattern U) (v : Pattern V) (ε : ℝ) : Prop :=
  EvenBound (wire (Grid.graph (box n)) (block n U) (block n V)
    (blockPattern n u) (blockPattern n v))
      (.inr (true,true)) (.inr (true,false)) (.inr (false,true)) (.inr (false,false)) ε

lemma exhaust (hd : Disjoint U V) {ε : ℝ} (h : ∀ᶠ n in atTop, Wired n u v ε) :
    Bound (table (pair ν.val U V) u v) ε := by
  let A n := table (fun s t => eventProb n (cylinder s ∩ cylinder t)) u v
  refine Bound.limit (A := A) (fun _ _ _ => tendsto_pair ν _ _) ?_
  filter_upwards [h, eventually_subset_box U, eventually_subset_box V] with n hn hu hv
  have hd' : Disjoint (block n U) (block n V) :=
    Finset.disjoint_left.mpr fun _ hi hj => Finset.disjoint_left.mp hd
      (mem_block.mp hi) (mem_block.mp hj)
  have hb := bound_of_wire (Grid.graph (box n)) hd' (blockPattern n u) (blockPattern n v) hn
  refine hb.divide (freeBoxPartition_pos n) ?_
  intro s t r
  dsimp only [A, table]
  rw [eventProb_pair hu hv (fun i => if u i then true else s)
      (fun j => if v j then r else if r then t else !t), mul_div_cancel₀ _ (freeBoxPartition_pos n).ne']
  rfl

def EvenGain (ν : CriticalState) : Prop :=
  ∃ (b : ℕ) (C ζ : ℝ), 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
    ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
      ∀ U V : Finset Site, (∀ x ∈ U, latticeRadius (x-o) ≤ r) →
        (∀ y ∈ V, R ≤ latticeRadius (y-o)) →
        ∀ u : Pattern U, ∀ v : Pattern V, ∀ᶠ n in atTop,
          Wired n u v (C * ((r:ℝ)/R)^ζ * (density ν R / density ν r))

theorem pivot_of_even (h : EvenGain ν) : Mixing.SignedPivot ν := by
  obtain ⟨b,C,ζ,hb,hC,hζ,he⟩ := h
  obtain ⟨d,_,hh⟩ := pattern_density ν
  refine ⟨max b d, 16*C, ζ, hb.trans (le_max_left _ _), by positivity, hζ, ?_⟩
  intro o r R hr hR S T hs ht i j
  have h₁ := (Nat.mul_le_mul_right r (le_max_left b d)).trans hR
  have h₂ := (Nat.mul_le_mul_right r (le_max_right b d)).trans hR
  have hrR : r < R := (show r < b*r from by
    have hm := Nat.mul_le_mul_right r hb
    omega).trans_le h₁
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hi hj =>
    hrR.not_ge ((ht x hj).trans (hs x hi))
  have hpos := density_pos ν hr
  have hpos' := density_pos ν (hr.trans hrR)
  have hb' := exhaust ν i j hd (he o r R hr h₁ S T hs ht i j)
  exact (normalize ν i j (by positivity) (fun s t => (hh o r R hr h₂ S T hs ht s t).2)
    (pattern_mass_le_plus ν i) (pattern_mass_le_plus ν j) hb').trans_eq (by ring)

end UniqueCFT.SignedPivot
end
