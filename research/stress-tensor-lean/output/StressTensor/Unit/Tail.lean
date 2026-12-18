module

public import StressTensor.Unit.Lift
public import StressTensor.Unit.Profile
public import StressTensor.Affine.Locality.Crop
public import StressTensor.Mirror.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncation of one cell at a fixed odd side s. Applying the linear
coefficient to the difference of two readings loses only the volume
of the larger support. Summing over comparable cutoffs preserves the
uniformity in s. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (domain fixed fixed_local affineIncrement)
open StressTensor.Affine.Locality (Tail)
open StressTensor.Mirror (Scalar forecast reading Character Inside)
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (L2Bound)

variable {ν : CriticalState} {s N : ℕ} {δ M M' B : ℝ} {j : Channel} {A : Tensor}

theorem diff_local (ν : CriticalState) (s : ℕ) (M M' : ℝ) (A : Tensor) :
    SpinLocal (domain s M' ∪ domain s M) (fixed ν s M' A - fixed ν s M A) :=
  ((fixed_local ν s M' A).mono Finset.subset_union_left).sub
    ((fixed_local ν s M A).mono Finset.subset_union_right)

theorem diff_inside (h : M ≤ M') :
    Inside ((s:ℝ)*M') (domain s M' ∪ domain s M) := by
  intro i hi
  rcases Finset.mem_union.mp hi with hu | hu
  · exact Cell.inside_box _ i hu
  exact ((Cell.inside_box _).mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s))) i hu

theorem diff_norm (h : L2Bound ν.val.toMeasure
    (fun σ => affineIncrement ν s M' A σ - affineIncrement ν s M A σ) B) :
    ‖reading ν (diff_local ν s M M' A)‖ ≤ (s:ℝ) ^ (-3:ℝ) * B := by
  have he : reading ν (diff_local ν s M M' A) =
      ((s:ℝ) ^ (-3:ℝ)) • h.memLp.toLp _ := by
    apply Lp.ext
    filter_upwards [Mirror.reading_ae ν (diff_local ν s M M' A), h.memLp.coeFn_toLp,
      Lp.coeFn_smul ((s:ℝ) ^ (-3:ℝ)) (h.memLp.toLp _)] with σ hr hg hm
    rw [hr, hm, Pi.smul_apply, hg]
    simp only [fixed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h.norm_le (by positivity)

theorem diff_character (ν : CriticalState) (j : Channel) (hs : Odd s) (M M' : ℝ) :
    Character j.frame (fixed ν s M' j.polarization - fixed ν s M j.polarization) := by
  rw [profile_frame]
  exact (Affine.fixed_character ν hs M' j).sub (Affine.fixed_character ν hs M j)

private theorem volume_cost {x C : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hs : 0 < (s:ℝ))
    (hx : 4 ≤ x) (hy : x ≤ M') (hz : M' ≤ 2*x) (N : ℕ) :
    C * ((s:ℝ) * M') ^ 3 * ((s:ℝ) ^ (-3:ℝ) * (B * x ^ (-(N:ℝ)))) ≤
      8 * C * B * x ^ (3 - (N:ℝ)) := by
  have px : 0 < x := by linarith only [hx]
  have py := px.trans_le hy
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hs.le py.le) (mul_le_mul_of_nonneg_left hz hs.le) 3) hc)
    (by positivity : 0 ≤ (s:ℝ) ^ (-3:ℝ) * (B * x ^ (-(N:ℝ))))).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add px, Real.rpow_ofNat, Real.rpow_neg hs.le 3,
    Real.rpow_ofNat]
  field_simp
  ring

theorem coefficient_tail (q : Scalar ν j δ) (ht : Tail ν j.polarization) (hN : 4 ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ x y : ℝ, 4 ≤ x → x ≤ y →
      |q.coeff (fixed ν s y j.polarization) - q.coeff (fixed ν s x j.polarization)| ≤
        B * x ^ (3 - (N:ℝ)) := by
  obtain ⟨B, hb, he⟩ := ht N
  obtain ⟨C, hc, hq⟩ := q.bound
  obtain ⟨r, hr⟩ := eventually_atTop.mp hq
  refine ⟨2 * (8 * C * B), by positivity, ?_⟩
  filter_upwards [he, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hu hs ho
  have hp : 0 < (s:ℝ) := by exact_mod_cast ho.pos
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  refine dyadic_uniform (F := fun x => q.coeff (fixed ν s x j.polarization))
    (by linarith only [hn]) (by positivity) ?_
  intro x y hx hy hz
  have hs' : r ≤ (s:ℝ)*y := hs.trans (le_mul_of_one_le_right hp.le (by linarith only [hx,hy]))
  have hv := (hr _ hs' _ _ (diff_local ν s x y j.polarization)
    (diff_character ν j ho x y) (diff_inside hy)).1
  rw [← map_sub]
  exact hv.trans ((mul_le_mul_of_nonneg_left (diff_norm (hu ho x y hx hy))
    (by have : 0 < y := by linarith only [hx,hy]
        positivity)).trans (volume_cost hc hb hp hx hy hz N))

end StressTensor.Unit
end
