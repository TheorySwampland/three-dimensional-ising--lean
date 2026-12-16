module

public import UniqueCFT.Lattice.Report.ReverseExterior
import Mathlib.Tactic.Ring

/-! Two-sided testing of the finite reverse kernel. Given spins, tests of
fine letters in disjoint coarse regions are conditionally independent
even after the coarse reports have been prescribed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.BlockRule

open QFTModel.Ising3D
open scoped Classical

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
    {c : I → Site} (T : BlockRule c A B) (q : I → Law A)
    {D O : Finset Site} (y : Site → B) {f g : (I → A) → ℝ}

def interior (c : I → Site) (D : Finset Site) : Finset I :=
  Finset.univ.filter fun i => c i ∈ D

omit [DecidableEq I] in
theorem mem_interior {i : I} : i ∈ interior c D ↔ c i ∈ D :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

omit [Fintype A] [DecidableEq I] in
theorem probability_inside (D : Finset Site) :
    Reads (interior c D) (T.probability D y) := by
  intro x z h
  exact Finset.prod_congr rfl fun j hj => congrArg (fun p : Law B => p.mass (y j))
    (T.respects j x z fun i hi => h i (mem_interior.mpr (hi.symm ▸ hj)))

theorem split_mean (hd : D ⊆ O) (hf : Reads (interior c D)ᶜ f) (hg : Reads (interior c D) g) :
    let p := Law.array q
    p.mean (fun x => T.probability O y x * (f x * g x)) =
      p.mean (fun x => T.probability (O \ D) y x * f x) *
        p.mean (fun x => T.probability D y x * g x) := by
  intro p
  have h₁ : Reads (interior c D)ᶜ (fun x => T.probability (O \ D) y x * f x) := by
    intro x z h
    refine congrArg₂ (· * ·) (T.probability_inside y _ _ _ ?_) (hf x z h)
    intro i hi
    exact h i (Finset.mem_compl.mpr fun hc =>
      (Finset.mem_sdiff.mp (mem_interior.mp hi)).2 (mem_interior.mp hc))
  have h₂ : Reads (interior c D) (fun x => T.probability D y x * g x) := fun x z h =>
    congrArg₂ (· * ·) (T.probability_inside y D x z h) (hg x z h)
  have hsplit (x) : T.probability O y x = T.probability (O \ D) y x * T.probability D y x :=
    (Finset.prod_sdiff hd).symm
  rw [← Law.array_disjoint h₁ h₂ disjoint_compl_left q]
  exact congrArg p.mean (funext fun x => by rw [hsplit]; ring)

theorem split_outer (hd : D ⊆ O) (hf : Reads (interior c D)ᶜ f) :
    let p := Law.array q
    p.mean (fun x => T.probability O y x * f x) =
      p.mean (fun x => T.probability (O \ D) y x * f x) * p.mean (T.probability D y) := by
  simpa only [mul_one] using
    T.split_mean q y hd hf (g := fun _ => 1) (fun _ _ _ => rfl)

theorem reverse_pair (hd : D ⊆ O) (hf : Reads (interior c D)ᶜ f) (hg : Reads (interior c D) g) :
    let p := Law.array q
    p.mean (fun x => T.probability O y x * (f x * g x)) =
      p.mean (fun x => T.probability O y x * f x) * (p.observed T.law D y).mean g := by
  intro p
  have hw : p.mean (T.probability D y) * (p.observed T.law D y).mean g =
      p.mean (fun x => T.probability D y x * g x) :=
    p.tilt_mul_mean (L := T.probability D y)
      (fun x => Finset.prod_pos fun i _ => (T.law i x).positive _) g
  rw [T.split_mean q y hd hf hg, T.split_outer q y hd hf, mul_assoc, hw]

end UniqueCFT.Report.BlockRule
end
