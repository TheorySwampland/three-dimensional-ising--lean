module

public import UniqueCFT.Lattice.Report.Arc.Far.InteriorSlot
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorPower
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorRate
import Mathlib.Tactic.Ring

/-! Every retained level of energy strictly above three disappears
in normalized coordinates. Slowing the interior scale once suffices
for all fixed offsets of the two exponents. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Filter Null
open scoped Topology TensorProduct

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X ≃L[ℝ] X} {C : Z ≃L[ℝ] Z}
    {b p q : ℕ} {e : ℝ}

theorem interior_operator_decay (hb : 2 ≤ b) (he : 3 < e)
    (ht : PowerEstimate b p 3 T) (hc : PowerEstimate b q e C) (J : ℕ → X →L[ℝ] Z)
    (hj : ∃ s : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, ‖J r‖ ≤ K * ((b:ℝ)^r)^s) :
    ∀ᶠ d : ℕ in atTop, ∀ i j : ℕ,
      Tendsto (fun k : ℕ => (C.toContinuousLinearMap^(k+i+j)).comp
        ((J (k/(d+1)+i)).comp (T.symm.toContinuousLinearMap^(k+i+j)))) atTop (𝓝 0) := by
  obtain ⟨a,L,ha,ha',hL,hh⟩ := interior_power hb he ht hc
  obtain ⟨s,K,hK,hj⟩ := hj
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').mul_const ((b:ℝ)^s)).comp
    (tendsto_add_atTop_nat 1)
  rw [zero_mul] at hz
  filter_upwards [hz.eventually_lt_const zero_lt_one] with d hd i j
  have hd' : a^(d+1) * (b:ℝ)^s < 1 := hd
  have hlim := (interior_scale_decay ha.le hb hd' i j).const_mul (L*K)
  rw [mul_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
  let n := k+i+j
  let r := k/(d+1)+i
  let U := C.toContinuousLinearMap^n
  let W := T.symm.toContinuousLinearMap^n
  refine (U.opNorm_comp_le ((J r).comp W)).trans
    ((mul_le_mul_of_nonneg_left ((J r).opNorm_comp_le W) (norm_nonneg _)).trans ?_)
  rw [mul_comm ‖J r‖,← mul_assoc]
  exact (mul_le_mul (hh n) (hj r) (norm_nonneg _) (mul_nonneg hL (pow_nonneg ha.le _))).trans_eq
    (by change L * a^n * (K * ((b:ℝ)^r)^s) = L*K * (a^n * ((b:ℝ)^r)^s); ring)

variable {A B U H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ B]

theorem interior_high (hb : 2 ≤ b) (he : 3 < e)
    (ht : PowerEstimate b p 3 T) (hc : PowerEstimate b q e C)
    (D : Differential A B) (M : Mark A U →ₗ[A] Local A Y) (V : Local B Y)
    (L : Local B Y →ₗ[B] Mark B H) (E : X →ₗ[ℝ] Mark A U) (G : Mark B H →ₗ[ℝ] Z)
    (hL : let _ := localTopology Y; ScalarRead L) :
    ∀ᶠ d : ℕ in atTop, ∀ i j : ℕ, ∀ x : X,
      Tendsto (fun k : ℕ => (C.toContinuousLinearMap^(k+i+j)) (G (L
        (interior D M (E ((T.symm.toContinuousLinearMap^(k+i+j)) x)) V
          (taper hb (k/(d+1)+i) 0))))) atTop (𝓝 0) := by
  have hs := interior_operator_decay hb he ht hc _ (interiorSlot_bound D M V L E G hb hL)
  filter_upwards [hs] with d hd i j x
  have ha := ((ContinuousLinearMap.apply ℝ Z x).continuous.tendsto _).comp (hd i j)
  simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply,interiorSlot_apply,zero_apply] using ha

end UniqueCFT.Report.Arc.Far
end
