module

public import QFTModel.Ising3D.Definition
public import UniqueCFT.Lattice.Mirror.Center

/-! Count one power for each lattice difference and one for an odd
coordinate reflection. Only finite combinations are allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Virial

open QFTModel.Ising3D
open UniqueCFT.Mixing

/-- A reading of order j has j extra powers in separated averages. The
zeroth order atoms are arbitrary finite spin-flip-even readings. -/
inductive Order : ℕ → (SpinConfiguration → ℝ) → Prop where
  | atom {S : Finset Site} {F : SpinConfiguration → ℝ} {j : ℕ}
      (hf : SpinLocal S F) (he : ∀ σ, F (fun x => !(σ x)) = F σ)
      (hj : j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection 0 i) = -F σ)) : Order j F
  | const {j : ℕ} (c : ℝ) : Order j (fun _ => c)
  | add {j : ℕ} {F G : SpinConfiguration → ℝ} (hf : Order j F) (hg : Order j G) :
      Order j (fun σ => F σ + G σ)
  | scale {j : ℕ} {F : SpinConfiguration → ℝ} (c : ℝ) (hf : Order j F) :
      Order j (fun σ => c * F σ)
  | diff {j : ℕ} {F : SpinConfiguration → ℝ} (d : Site) (hf : Order j F) :
      Order (j + 1) (fun σ => shiftReading d F σ - F σ)

variable {F G : SpinConfiguration → ℝ} {j : ℕ}

theorem Order.sub (hf : Order j F) (hg : Order j G) : Order j (fun σ => F σ - G σ) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Order.finsetSum {ι : Type*} (s : Finset ι) {f : ι → SpinConfiguration → ℝ}
    (h : ∀ i ∈ s, Order j (f i)) : Order j (fun σ => ∑ i ∈ s, f i σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Order.const (j := j) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Order.support (h : Order j F) : ∃ S : Finset Site, SpinLocal S F := by
  induction h with
  | atom hf _ _ => exact ⟨_, hf⟩
  | const _ => exact ⟨∅, fun _ _ _ => rfl⟩
  | add _ _ ih ig =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ig
    exact ⟨s ∪ t, fun σ τ he => congrArg₂ (· + ·)
      ((hs.mono Finset.subset_union_left) σ τ he)
      ((ht.mono Finset.subset_union_right) σ τ he)⟩
  | scale c _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun σ τ he => congrArg (c * ·) (hs σ τ he)⟩
  | diff d _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, fun σ τ he => congrArg₂ (· - ·)
      (((hs.shift d).mono Finset.subset_union_left) σ τ he)
      ((hs.mono Finset.subset_union_right) σ τ he)⟩

end StressTensor.IsingIII.Covariance.Template.Virial
end
