module

public import UniqueCFT.Lattice.Report.Arc.MarkedNil
public import UniqueCFT.Lattice.Report.Arc.Far.Interior

/-! The scalar factors in the normalized flows cancel exactly
between the incoming and outgoing marked slots. A right inverse
on the original slot suffices for the incoming power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Rigidity.Arc Rigidity.Ward QFTModel.Ising3D
open scoped TensorProduct

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Module A E] (C : Module.End A E) {U : E →L[ℝ] E} {τ c : ℝ}

omit [Algebra ℝ A] in
theorem flow_scaled (h : ∀ x, flow U τ x = c • C x) (k : ℕ) (x : E) :
    flow U (k*τ) x = c^k • ((C^k) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,flow_apply,h,map_smul,ih,
      smul_smul,pow_succ' c,pow_succ C,mul_apply_eq_comp]

omit [Algebra ℝ A] in
theorem flow_preimage (T : Module.End ℝ E) (hT : ∀ x, C (T x) = x)
    (h : ∀ x, flow U τ x = c • C x) (k : ℕ) (x : E) :
    (T^k) x = c^k • flow U (-(k*τ)) x := by
  have hi : (C^k) ((T^k) x) = x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp]
      rw [hT,ih]
  exact (flow_cancel U (k*τ) ((T^k) x)).symm.trans (by rw [flow_scaled C h,hi,map_smul])

end

variable {H Y : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

abbrev markOperator (P : Module.End B (Mark B H)) :=
  inducedOperator (E := Mark B H) (F := Mark B H) (P.restrictScalars ℝ)

set_option maxHeartbeats 800000 in
theorem Differential.interior_flow (D : Differential A B)
    (C : Module.End A (Mark A H)) (T : Module.End ℝ (Mark A H))
    (hT : ∀ x, C (T x) = x) (L : Local B Y →ₗ[B] Mark B H)
    (M : Mark A H →ₗ[A] Local A Y) (hm : ∀ x, L (D.lowerMap M x) = x)
    (V : Local B Y) (χ : Site →₀ ℝ) (b τ : ℝ) (k : ℕ) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedComplete (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    let _ := inducedComplete (Mark B H)
    ∀ (X : Mark A H →L[ℝ] Mark A H) (Z : Mark B H →L[ℝ] Mark B H),
      flow X τ = markedStep b C → flow Z τ = markedStep b (D.lowerMap C) →
      ∀ x : Mark A H,
      (D.lowerMap C ^ k) (L (Far.interior D M ((T^k) x) V χ)) =
      flow Z (k*τ)
        (markOperator (connection D L M V χ) (D.projectTensor H (flow X (-(k*τ)) x)) +
          D.dotTensor H (flow X (-(k*τ)) x)) := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedComplete (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let _ := inducedComplete (Mark B H)
  dsimp only
  intro X Z hX hZ x
  have hx (y) : flow X τ y = b^3 • C y := by rw [hX]; rfl
  have hz (y) : flow Z τ y = b^3 • D.lowerMap C y := by rw [hZ]; rfl
  let p := D.projectTensor H
  let δ := D.dotTensor H
  let P := markOperator (connection D L M V χ)
  have he (y) : L (Far.interior D M y V χ) = P (p y) + δ y := by
    rw [Far.interior,map_add,hm]
    rfl
  rw [he,flow_preimage C T hT hx,flow_scaled (D.lowerMap C) hz,
    map_smul,map_smul,map_smul,←smul_add,(D.lowerMap C ^ k).map_smul_of_tower]

end UniqueCFT.Report.Arc
end
