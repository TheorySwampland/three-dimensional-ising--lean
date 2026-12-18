module

public import StressTensor.Agreement.Dyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A positive gain in each discrete halving step suffices to remove the
cutoff. The innermost step compares radius zero and one, so no lattice
contact is discarded without paying its error. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (TestBound test_bound physicalBox)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {a ρ R M C η : ℝ}

/-- Geometric sum for repeated integer division by two. -/
def dyadicCost (η : ℝ) := (1 - (1 / 2 : ℝ) ^ η)⁻¹

theorem dyadicCost_pos (hη : 0 < η) : 0 < dyadicCost η :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hη))

/-- The total loss from radius zero to integer radius t, assuming only
a bound on each signed change from t/2 to t. -/
theorem dyadic_sum (F : ℕ → ℝ) (ha : 0 < a) (hc : 0 ≤ C) (hη : 0 < η)
    (h : ∀ t : ℕ, 0 < t → a * t ≤ 1 → |F (t/2) - F t| ≤ C * (a * t)^η)
    (t : ℕ) (ht : a * t ≤ 1) :
    |F 0 - F t| ≤ C * dyadicCost η * (a * t)^η := by
  have hd := dyadicCost_pos hη
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t.eq_zero_or_pos with rfl | hp
    · rw [sub_self, abs_zero]
      positivity
    have hlt := Nat.div_lt_self hp (by decide : 1 < 2)
    have ht' : a * ((t / 2 : ℕ) : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt.le) ha.le).trans ht
    have hh : a * ((t / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (a * t) := by
      have hk : ((t / 2 : ℕ) : ℝ) * 2 ≤ (t : ℝ) := by exact_mod_cast Nat.div_mul_le_self t 2
      linarith only [mul_le_mul_of_nonneg_left hk ha.le]
    calc
      _ ≤ |F 0 - F (t/2)| + |F (t/2) - F t| := abs_sub_le _ _ _
      _ ≤ C * dyadicCost η * ((1 / 2 : ℝ) * (a * t))^η + C * (a * t)^η :=
        add_le_add ((ih _ hlt ht').trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh hη.le) (by positivity)))
            (h t hp ht)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have hne : 1 - (1 / 2 : ℝ)^η ≠ 0 := (inv_pos.mp hd).ne'
        unfold dyadicCost
        field_simp
        ring

/-- Converting a physical cutoff to the first exterior integer shell
costs at most a factor two once the mesh is smaller than the cutoff. -/
theorem ceil_radius_le (ha : 0 < a) (h : a ≤ ρ) :
    a * (⌈ρ / a⌉₊ : ℝ) ≤ 2 * ρ := by
  have ht := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
    (div_nonneg (ha.le.trans h) ha.le)) ha
  rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at ht
  linarith only [ht, h]

/-- The physical volume of all lattice centers meeting the tensor test
is bounded without asymptotic counting. -/
theorem physical_box_volume (ha : 0 < a) (ha' : a ≤ 1) (hR : 0 ≤ R) :
    ((physicalBox R a).card : ℝ) * a^3 ≤ (2*R+1)^3 := by
  have he : ((physicalBox R a).card : ℝ) = (2 * (⌊R/a⌋₊ : ℝ) + 1)^3 :=
    box_card_cast _
  rw [he, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have ht := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hR ha.le))
  linarith only [ha', ht]

theorem near_cost (ha : 0 < a) (h : a ≤ ρ) (hr : ρ ≤ 1 / 2) (hc : 0 < C) (hη : 0 < η)
    (hH : IsTensorTest H) (hf : IsCompactFamily f) (hw : TestBound H f R M)
    (hb : ∀ o ∈ physicalBox R a, ∀ t : ℕ, 0 < t → a * t ≤ 1 →
      |rawCut ν z ℓ H f a o (t/2) - rawCut ν z ℓ H f a o t| ≤
        C * a^3 * (a*t)^η) :
    |smearedMoment ν z ℓ a H f - ∫ p, cutStep ν z ℓ H f ρ a p| ≤
      (2*R+1)^3 * C * dyadicCost η * (2*ρ)^η := by
  have hd := dyadicCost_pos hη
  have hρ := ha.trans_le h
  have ht := ceil_radius_le ha h
  have ht' := ht.trans (by linarith only [hr] : 2 * ρ ≤ 1)
  rw [rawCut_zero_sum ν z ℓ ha hH hf hw, rawCut_sum ν z ℓ ha hH hf hw ρ,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hv := physical_box_volume ha (by linarith only [h, hr]) (zero_le_one.trans hw.radius)
  calc
    _ ≤ ∑ _o ∈ physicalBox R a, C * a^3 * dyadicCost η * (2*ρ)^η := by
      refine Finset.sum_le_sum fun o ho => ?_
      exact (dyadic_sum (rawCut ν z ℓ H f a o) ha (by positivity : 0 ≤ C*a^3)
        hη (hb o ho) _ ht').trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht hη.le) (by positivity))
    _ = ((physicalBox R a).card : ℝ) * a^3 * C * dyadicCost η * (2*ρ)^η := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr

/-- Summing all inner shells gives the signed near-removal estimate,
uniform over sufficiently small meshes for every fixed positive cutoff. -/
theorem dyadic_removal (hb : DyadicBound ν z ℓ) : NearRemoval ν z ℓ := by
  intro m f hf H hH ε hε
  obtain ⟨R, M, hw⟩ := test_bound hH hf
  obtain ⟨C, η, hc, hη, h⟩ := hb m f hf H hH R M hw
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun ρ : ℝ => (2*R+1)^3 * C * dyadicCost η * (2*ρ)^η)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero, Real.zero_rpow hη.ne'] using
      (((ht.const_mul (2 : ℝ)).rpow_const (p := η) (Or.inr hη.le)).const_mul
        ((2*R+1)^3 * C * dyadicCost η))
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const (half_pos one_pos),
    hlim.eventually_le_const hε] with ρ hρ hr hcost
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const (show 0 < ρ from hρ), h]
    with a ha ha' hb'
  exact (near_cost ha ha' hr hc hη hH hf hw hb').trans hcost

end StressTensor.Agreement
end
