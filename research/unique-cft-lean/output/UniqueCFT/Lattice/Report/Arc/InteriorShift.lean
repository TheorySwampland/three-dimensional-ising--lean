module

public import UniqueCFT.Lattice.Report.Arc.InteriorLevel
public import UniqueCFT.Lattice.Report.Arc.InteriorLimit
public import UniqueCFT.Lattice.Report.Arc.CalibratedLeg

/-! At the actual shifted levels the conjugated insertion equals
the corrected derivative and the relative-radius flux, with a
geometrically small remainder uniform in the marked input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Differential

open Rigidity.Arc Rigidity.Ward QFTModel.Ising3D Filter Real Null
open scoped TensorProduct Topology

variable {A B H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

set_option maxHeartbeats 1300000 in
theorem interior_shift (D : Differential A B) (a : Base A)
    (C : Module.End A (Mark A H)) (T : Module.End ℝ (Mark A H))
    (hT : ∀ x, C (T x) = x) (L : Local B Y →ₗ[B] Mark B H)
    (M : Mark A H →ₗ[A] Local A Y) (hm : ∀ x, L (D.lowerMap M x) = x)
    (V : Local B Y) (χ : ℕ → Site →₀ ℝ)
    {b c U W : ℝ} (hb : 1 < b)
    (hC : a.Small 1 (C - algebraMap ℝ A (exp (-log b*3)) • LinearMap.id))
    (hc : 0 < c) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedComplete (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    let _ := inducedComplete (Mark B H)
    let τ := log b
    let Z := generator τ a.order (markedStep b (D.lowerMap C))
    let p := D.projectTensor H
    let δ := D.dotTensor H
    let P := fun j => connection D L M V (χ j)
    ∀ (Γ S : Mark B H →L[ℝ] Mark B H) (J : ℝ → Mark B H →L[ℝ] Mark B H),
      Flux Z J S →
      (∀ j : ℕ, 1 ≤ j → ‖markOperator (P j) - J (j*τ) - Γ‖ ≤
        U/(exp (j*τ))^c + W*(exp (j*τ))^(-1/2:ℝ)) →
      (∀ x, ∀ l : Mark B H →ₗ[ℝ] ℝ, Tendsto (fun j => l
        ((D.lowerMap C * P (j+1) - P j * D.lowerMap C) x)) atTop (𝓝 (l (D.dotMap C x)))) →
      ∀ d i j : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ k : ℕ in atTop, ∀ x : Mark A H,
        let n := k+i+j
        let l := k/(d+1)+i
        ‖(D.lowerMap C ^ n) (L (Far.interior D M ((T^n) x) V (χ l))) -
          ((δ + Γ.comp p) x + J (l*τ-n*τ) (p x))‖ ≤ K*r^k*‖p x‖ := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedComplete (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let _ := inducedComplete (Mark B H)
  let τ := log b
  let X := generator τ a.order (markedStep b C)
  let Z := generator τ a.order (markedStep b (D.lowerMap C))
  let P := fun j => connection D L M V (χ j)
  dsimp only
  intro Γ S J hJ hP hR d i j
  have ht : 0 < τ := log_pos hb
  obtain ⟨hX,hZ⟩ := D.marked_exp_nil a C (zero_lt_one.trans hb) hC
  obtain ⟨hp,_,hQ⟩ := D.calibrated_leg a C P hb hC hc hU hW Γ S J hJ hP hR
  obtain ⟨α,ha,hs⟩ := Far.log_comparison ht d i j
  obtain ⟨r,hr,hr',K,hK,h⟩ := D.interior_decay C T hT L M hm V
    (fun k => χ (k/(d+1)+i)) b τ
    (n := fun k => k+i+j) (s := fun k => (↑(k/(d+1)+i) : ℝ)*τ)
    (Far.shift_tends i j) ha hs hc hU hW X Z Γ S J
    (generator_step ht.ne' hX) (generator_step ht.ne' hZ)
    (generator_nilpotent hZ) hJ hp hQ (by
      filter_upwards [Far.level_comparison d i j] with k hk
      exact hP _ hk.1)
  refine ⟨r,hr,hr',K,hK,?_⟩
  filter_upwards [h] with k hk x
  exact (hk x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le
      (show k ≤ k+i+j by omega)) hK) (norm_nonneg _))

end UniqueCFT.Report.Arc.Differential
end
