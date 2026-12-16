module

public import UniqueCFT.Lattice.Report.Arc.JetLeg
public import UniqueCFT.Lattice.Report.Arc.Commutator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The coefficient differential on a marked tensor slot has
the exact one-leg commutator dictated by the finite cutoff. Its
logarithmic generator is intertwined at every real time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Rigidity.Arc Rigidity.Ward Filter
open scoped Topology TensorProduct

variable {A B H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

def markedStep (b : ℝ) (C : Module.End A (Mark A H)) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    Mark A H →L[ℝ] Mark A H := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  exact b^3 • inducedOperator (E := Mark A H) (F := Mark A H) (C.restrictScalars ℝ)

set_option maxHeartbeats 800000 in
theorem Differential.marked_leg (D : Differential A B) (C : Module.End A (Mark A H))
    (P : ℕ → Module.End B (Mark B H)) (b : ℝ) (m : ℕ) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedComplete (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    let _ := inducedComplete (Mark B H)
    let U := markedStep b C
    let V := markedStep b (D.lowerMap C)
    let τ := Real.log b
    let p := D.projectTensor H
    let δ := D.dotTensor H
    ∀ (Γ S : Mark B H →L[ℝ] Mark B H) (J : ℝ → Mark B H →L[ℝ] Mark B H),
      τ ≠ 0 → (U-1)^m = 0 → (V-1)^m = 0 → Flux (generator τ m V) J S →
      (∀ y, Tendsto (fun k : ℕ => P k y - J (k*τ) y) atTop (𝓝 (Γ y))) →
      (∀ x, ∀ l : Mark B H →ₗ[ℝ] ℝ, Tendsto (fun j => l
        ((D.lowerMap C * P (j+1) - P j * D.lowerMap C) x)) atTop (𝓝 (l (D.dotMap C x)))) →
      (∀ x, p (generator τ m U x) = generator τ m V (p x)) ∧
      (∀ x, (δ + Γ.comp p) (generator τ m U x) =
        generator τ m V ((δ + Γ.comp p) x) + S (p x)) ∧
      ∀ t x, twist (generator τ m U) (generator τ m V) (δ + Γ.comp p) t x =
        (δ + Γ.comp p) x + J t (p x) := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedComplete (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let _ := inducedComplete (Mark B H)
  let U := markedStep b C
  let V := markedStep b (D.lowerMap C)
  let p := D.projectTensor H
  let δ := D.dotTensor H
  let R := fun j => inducedOperator (E := Mark B H) (F := Mark B H) ((P j).restrictScalars ℝ)
  dsimp only
  intro Γ S J ht hU hV hf hP hc
  have hu (x : Mark A H) : U x = b^3 • C x := rfl
  have hv (x : Mark B H) : V x = b^3 • D.lowerMap C x := rfl
  have hp (x) : p (U x) = V (p x) := by
    rw [hu,hv,map_smul]
    exact congrArg ((b^3 : ℝ) • ·) (D.lower_apply C x)
  have hd (x) : δ (U x) - V (δ x) = b^3 • D.dotMap C (p x) := by
    rw [hu,hv,map_smul,←smul_sub]
    have he : δ (C x) = D.dotMap C (p x) + D.lowerMap C (δ x) := D.dot_apply C x
    rw [he,add_sub_cancel_right]
  refine generator_leg (P := R) (δ := δ) (Γ := Γ) ht hU hV hp hf hP ?_
  intro x l
  rw [hd,map_smul,smul_eq_mul]
  refine ((hc (p x) l).const_mul (b^3)).congr fun j => ?_
  rw [hv,hv,map_smul,←smul_sub,map_smul,smul_eq_mul]
  rfl

end UniqueCFT.Report.Arc
end
