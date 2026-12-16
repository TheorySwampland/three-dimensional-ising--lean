module

public import UniqueCFT.Lattice.TwoPoint.Basic
import UniqueCFT.Lattice.TwoPoint.Reflection

/-! Reflection positivity transfers axial convergence to asymptotic
continuity at every nonzero physical displacement. The mirror is placed
halfway along a nonzero coordinate of the limiting displacement. The two
diagonal and the cross term all approach the same positive axial distance.
No derivative estimate on the lattice is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter Metric QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation translationSite)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (spinCorrelation_abs)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {F : ℝ → ℝ} {x : Point 2} {u v : ℕ → Site}

private theorem scaled_reflection (ν : CriticalState) (B : ℝ) (i : Fin 3)
    (x y : Site) (k : ℤ) (hk : 0 ≤ k) (hx : k ≤ x i) (hy : k ≤ y i) :
    (spinCorrelation ν x / B - spinCorrelation ν y / B) ^ 2 ≤
      (spinCorrelation ν (Pi.single i (2 * k)) / B) *
        (spinCorrelation ν (Pi.single i (2 * (x i - k))) / B +
          spinCorrelation ν (Pi.single i (2 * (y i - k))) / B -
          2 * (spinCorrelation ν (Function.update (y - x) i (x i + y i - 2 * k)) / B)) := by
  have h := mul_le_mul_of_nonneg_right (two_point_reflection ν i x y k hk hx hy)
    (sq_nonneg B⁻¹)
  simp only [div_eq_mul_inv]
  convert h using 1 <;> ring

private theorem tendsto_single (i : Fin 3) {k : ℕ → ℤ} {s : ℝ}
    (hk : Tendsto (fun j => a j * (k j : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun j => latticePoint (a j) (Pi.single i (k j))) atTop (𝓝 (Pi.single i s)) := by
  apply tendsto_pi_nhds.mpr
  intro l
  by_cases hl : l = i
  · simpa only [latticePoint, hl, Pi.single_eq_same] using hk
  · simp only [latticePoint, Pi.single_eq_of_ne hl, Int.cast_zero, mul_zero]
    exact tendsto_const_nhds

/-- All four terms of the reflection estimate are evaluated at the same
limiting axial displacement. The mirror may lie anywhere within o(1)
in physical units of the midpoint. -/
private theorem reflected_limits (h : AxialLimit ν p a F) (ha : IsVanishingMesh a)
    (i : Fin 3) (hi : 0 < x i)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 x))
    {k : ℕ → ℤ} (hk : Tendsto (fun j => a j * (k j : ℝ)) atTop (𝓝 (x i / 2))) :
    let G := fun j y => spinCorrelation ν y / normalization ν p (a j) ^ 2
    Tendsto (fun j => G j (Pi.single i (2 * k j)) *
      (G j (Pi.single i (2 * (u j i - k j))) + G j (Pi.single i (2 * (v j i - k j))) -
      2 * G j (Function.update (v j - u j) i (u j i + v j i - 2 * k j)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => a j * ((2 * k j : ℤ) : ℝ)) atTop (𝓝 (x i)) := by
    simpa only [Int.cast_mul, Int.cast_ofNat, mul_left_comm (a _) 2,
      mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hk.const_mul 2
  have hd {w : ℕ → Site} (hw : Tendsto (fun j => latticePoint (a j) (w j)) atTop (𝓝 x)) :
      Tendsto (fun j => a j * ((2 * (w j i - k j) : ℤ) : ℝ)) atTop (𝓝 (x i)) := by
    have ht' := ((tendsto_coord hw i).sub hk).const_mul 2
    rw [show 2 * (x i - x i / 2) = x i by ring] at ht'
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, mul_left_comm (a _) 2,
      mul_sub] using ht'
  have hcross : Tendsto (fun j => latticePoint (a j)
      (Function.update (v j - u j) i (u j i + v j i - 2 * k j))) atTop
      (𝓝 (Pi.single i (x i))) := by
    apply tendsto_pi_nhds.mpr
    intro l
    by_cases hl : l = i
    · have hlim := ((tendsto_coord hu i).add (tendsto_coord hv i)).sub ht
      rw [add_sub_cancel_right] at hlim
      simpa only [latticePoint, hl, Function.update_self, Pi.single_eq_same,
        Int.cast_sub, Int.cast_add, mul_sub, mul_add] using hlim
    · simpa only [latticePoint, Function.update_of_ne hl, Pi.single_eq_of_ne hl, Pi.sub_apply,
        Int.cast_sub, mul_sub, sub_self] using (tendsto_coord hv l).sub (tendsto_coord hu l)
  have ht' := h.near_axis ha hi i (tendsto_single i ht)
  have hu' := h.near_axis ha hi i (tendsto_single i (hd hu))
  have hv' := h.near_axis ha hi i (tendsto_single i (hd hv))
  have hw' := h.near_axis ha hi i hcross
  simpa only [two_mul, sub_self, mul_zero] using ht'.mul ((hu'.add hv').sub (hw'.const_mul 2))

private theorem increment_of_pos (h : AxialLimit ν p a F) (ha : IsVanishingMesh a)
    (i : Fin 3) (hi : 0 < x i)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 x)) :
    Tendsto (fun j => spinCorrelation ν (u j) / normalization ν p (a j) ^ 2 -
      spinCorrelation ν (v j) / normalization ν p (a j) ^ 2) atTop (𝓝 0) := by
  let k (j : ℕ) := translationSite (a j) (Pi.single i (x i / 2)) i
  have hk : Tendsto (fun j => a j * (k j : ℝ)) atTop (𝓝 (x i / 2)) := by
    have hw := tendsto_round ha (tendsto_const_nhds (x := (Pi.single i (x i / 2) : Point 2)))
    simpa only [Pi.single_eq_same] using tendsto_coord hw i
  let D (j : ℕ) := spinCorrelation ν (u j) / normalization ν p (a j) ^ 2 -
      spinCorrelation ν (v j) / normalization ν p (a j) ^ 2
  have hs : Tendsto (fun j => D j ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_
      (reflected_limits h ha i hi hu hv hk)
    filter_upwards [hk.eventually_const_lt (half_pos hi),
      hk.eventually_lt (tendsto_coord hu i) (half_lt_self hi),
      hk.eventually_lt (tendsto_coord hv i) (half_lt_self hi)] with j hj hj₁ hj₂
    have hp : 0 ≤ k j := (Int.cast_pos (R := ℝ) |>.mp
      (pos_of_mul_pos_right hj (ha.1 j).le)).le
    have hl : k j ≤ u j i := Int.cast_le (R := ℝ) |>.mp
      ((mul_lt_mul_iff_right₀ (ha.1 j)).mp hj₁).le
    have hr : k j ≤ v j i := Int.cast_le (R := ℝ) |>.mp
      ((mul_lt_mul_iff_right₀ (ha.1 j)).mp hj₂).le
    exact scaled_reflection ν _ i _ _ _ hp hl hr
  apply (tendsto_zero_iff_abs_tendsto_zero D).mpr
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using hs.sqrt

private theorem tendsto_abs (ha : IsVanishingMesh a)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x)) :
    Tendsto (fun j => latticePoint (a j) (fun i => |u j i|)) atTop (𝓝 (fun i => |x i|)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simpa only [latticePoint, Int.cast_abs, abs_mul, abs_of_pos (ha.1 _)]
    using (tendsto_coord hu i).abs

/-- At every nonzero physical displacement, microscopic choices of the
approximating sites have a vanishing effect on the normalized covariance. -/
theorem AxialLimit.increment (h : AxialLimit ν p a F) (ha : IsVanishingMesh a) (hx : x ≠ 0)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 x)) :
    Tendsto (fun j => spinCorrelation ν (u j) / normalization ν p (a j) ^ 2 -
      spinCorrelation ν (v j) / normalization ν p (a j) ^ 2) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (fun he => hx (funext he))
  have hh := increment_of_pos h ha i (abs_pos.mpr hi) (tendsto_abs ha hu) (tendsto_abs ha hv)
  simpa only [spinCorrelation_abs ν] using hh

end UniqueCFT.TwoPoint
end

