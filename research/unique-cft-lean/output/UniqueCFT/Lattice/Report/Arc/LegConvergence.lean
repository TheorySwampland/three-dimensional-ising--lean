module

public import UniqueCFT.Lattice.Report.Arc.InteriorShift

/-! The same calibrated constant controls the infinitesimal
identity and the spatially shifted slot. This keeps the derivative
of the incoming real tensor, including its nilpotent coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Differential

open Rigidity.Arc Rigidity.Ward QFTModel.Ising3D Filter Real Null
open scoped TensorProduct Topology

variable {A B H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

set_option maxHeartbeats 1200000 in
theorem leg_limit (D : Differential A B) (a : Base A)
    (C : Module.End A (Mark A H)) (T : Module.End ℝ (Mark A H))
    (hT : ∀ x, C (T x) = x) (L : Local B Y →ₗ[B] Mark B H)
    (M : Mark A H →ₗ[A] Local A Y) (hm : ∀ x, L (D.lowerMap M x) = x)
    (V : Local B Y) (χ : ℕ → Site →₀ ℝ)
    {b : ℝ} (hb : 1 < b)
    (hC : a.Small 1 (C - algebraMap ℝ A (exp (-log b*3)) • LinearMap.id)) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedComplete (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    let _ := inducedComplete (Mark B H)
    let τ := log b
    let X := generator τ a.order (markedStep b C)
    let Z := generator τ a.order (markedStep b (D.lowerMap C))
    let p := D.projectTensor H
    let δ := D.dotTensor H
    let P := fun j => connection D L M V (χ j)
    ∀ (S : Mark B H →L[ℝ] Mark B H) (J : ℝ → Mark B H →L[ℝ] Mark B H),
      Flux Z J S →
      (∃ Γ : Mark B H →L[ℝ] Mark B H, ∃ c U W : ℝ, 0 < c ∧ 0 ≤ U ∧ 0 ≤ W ∧
        ∀ j : ℕ, 1 ≤ j → ‖markOperator (P j) - J (j*τ) - Γ‖ ≤
          U/(exp (j*τ))^c + W*(exp (j*τ))^(-1/2:ℝ)) →
      (∀ x, ∀ l : Mark B H →ₗ[ℝ] ℝ, Tendsto (fun j => l
        ((D.lowerMap C * P (j+1) - P j * D.lowerMap C) x)) atTop (𝓝 (l (D.dotMap C x)))) →
      ∃ Γ : Mark B H →L[ℝ] Mark B H,
        let Q := δ + Γ.comp p
        (∀ x, p (X x) = Z (p x)) ∧
        (∀ x, Q (X x) = Z (Q x) + S (p x)) ∧
        ∀ d i j : ℕ, ∀ x : Mark A H, Tendsto (fun k : ℕ =>
          let n := k+i+j
          let l := k/(d+1)+i
          (D.lowerMap C ^ n) (L (Far.interior D M ((T^n) x) V (χ l))) -
            (Q x + J (l*τ-n*τ) (p x))) atTop (𝓝 0) := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedComplete (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let _ := inducedComplete (Mark B H)
  let P := fun j => connection D L M V (χ j)
  dsimp only
  intro S J hJ hP hR
  obtain ⟨Γ,c,U,W,hc,hU,hW,hΓ⟩ := hP
  obtain ⟨hp,hQ,_⟩ := D.calibrated_leg a C P hb hC hc hU hW Γ S J hJ hΓ hR
  refine ⟨Γ,hp,hQ,?_⟩
  intro d i j x
  obtain ⟨r,hr,hr',K,_,he⟩ := D.interior_shift a C T hT L M hm V χ hb hC hc hU hW
    Γ S J hJ hΓ hR d i j
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul K).mul_const
    ‖D.projectTensor H x‖
  rw [mul_zero,zero_mul] at ht
  exact squeeze_zero_norm' (he.mono fun _ hk => hk x) ht

end UniqueCFT.Report.Arc.Differential
end
