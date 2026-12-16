module

public import UniqueCFT.Lattice.Report.Arc.MarkedPower
public import UniqueCFT.Analysis.Rigidity.Ward.LegLimit

/-! Combine the critical eigenvalue, the commutator convergence
and the cutoff calibration before passing to a Ward slot. This
fixes the same logarithmic generator and connection for all time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Rigidity.Arc Rigidity.Ward Filter Real Null
open scoped TensorProduct Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℕ → E →L[ℝ] E} {J : ℝ → E →L[ℝ] E} {Γ : E →L[ℝ] E}
    {τ c M N : ℝ}

theorem calibrated_operator_limit (ht : 0 < τ)
    (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hP : ∀ j : ℕ, 1 ≤ j → ‖P j - J (j*τ) - Γ‖ ≤
      M/(exp (j*τ))^c + N*(exp (j*τ))^(-1/2:ℝ)) (x : E) :
    Tendsto (fun j : ℕ => P j x - J (j*τ) x) atTop (𝓝 (Γ x)) := by
  obtain ⟨r,hr,hr',he⟩ := calibration_decay (s := fun k : ℕ => k*τ) (n := id)
    ht hc hM hN (Eventually.of_forall fun _ => le_rfl)
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul (M+N)
  rw [mul_zero] at hg
  have hh : Tendsto (fun j : ℕ => P j - J (j*τ) - Γ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1,he] with j hj ht'
    exact (hP j hj).trans ht'
  let L : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have hx := (((L.continuous.tendsto _).comp hh).add_const (Γ x))
  change Tendsto (fun j : ℕ => P j x - J (j*τ) x - Γ x + Γ x) atTop
    (𝓝 (0 + Γ x)) at hx
  simpa only [zero_add,sub_add_cancel] using hx

end

variable {A B H : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

set_option maxHeartbeats 1000000 in
theorem Differential.calibrated_leg (D : Differential A B) (a : Base A)
    (C : Module.End A (Mark A H)) (P : ℕ → Module.End B (Mark B H))
    {b c M N : ℝ} (hb : 1 < b)
    (hC : a.Small 1 (C - algebraMap ℝ A (exp (-log b*3)) • LinearMap.id))
    (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 ≤ N) :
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
    ∀ (Γ S : Mark B H →L[ℝ] Mark B H) (J : ℝ → Mark B H →L[ℝ] Mark B H),
      Flux Z J S →
      (∀ j : ℕ, 1 ≤ j → ‖markOperator (P j) - J (j*τ) - Γ‖ ≤
        M/(exp (j*τ))^c + N*(exp (j*τ))^(-1/2:ℝ)) →
      (∀ x, ∀ l : Mark B H →ₗ[ℝ] ℝ, Tendsto (fun j => l
        ((D.lowerMap C * P (j+1) - P j * D.lowerMap C) x)) atTop (𝓝 (l (D.dotMap C x)))) →
      (∀ x, p (X x) = Z (p x)) ∧
      (∀ x, (δ + Γ.comp p) (X x) = Z ((δ + Γ.comp p) x) + S (p x)) ∧
      ∀ t x, twist X Z (δ + Γ.comp p) t x = (δ + Γ.comp p) x + J t (p x) := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedComplete (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let _ := inducedComplete (Mark B H)
  dsimp only
  intro Γ S J hJ hP hR
  obtain ⟨hU,hV⟩ := D.marked_exp_nil a C (zero_lt_one.trans hb) hC
  exact D.marked_leg C P b a.order Γ S J (log_pos hb).ne' hU hV hJ
    (calibrated_operator_limit (P := fun j => markOperator (P j)) (log_pos hb) hc hM hN hP) hR

end UniqueCFT.Report.Arc
end
