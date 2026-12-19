module

public import StressTensor.IsingIII.DoubleCone.Boundary.Derivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The variable-height and vertical prescriptions give the same
distributional limit, with no pointwise limit required. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter Set MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Config 2 n)} {b e s : ℝ} {Z : Param n → ComplexConfig 2 n}
    {F : ComplexConfig 2 n → ℂ}

variable {a : ℝ} {N : ℕ}

private theorem square_mem {t : ℝ} (ht : t ∈ Ioc 0 a) : t ^ 2 ∈ Ioc 0 (a ^ 2) :=
  ⟨sq_pos_of_pos ht.1, pow_le_pow_left₀ ht.1.le ht.2 _⟩

theorem pairing_radial (hK : IsCompact K) (hZ : Regular K (a ^ 2) Z)
    (hF : ∀ p ∈ interiorBox K (a ^ 2), ContDiffAt ℂ 1 F (Z p))
    (hl : Lift Z K (a ^ 2) radial (fun _ => 1)) :
    RadialDerivative (fun (A : Amplitude K (a ^ 2)) t s => pairing Z F A (t ^ 2) s) a := by
  intro A
  obtain ⟨B, hB⟩ := pairing_derivative (r := fun _ _ => 1) hK hZ hF A hl
    (A.varies_one hK radial)
  refine ⟨B, ?_⟩
  intro t ht s hs
  have hq := hB id (fun _ => s) (t ^ 2) (square_mem ht) hs contDiffAt_id contDiffAt_const
    (fun x => (hasDerivAt_id' _).prodMk (hasDerivAt_const _ (s,x)))
  simp only [one_smul, id_eq] at hq
  have ht' : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  exact HasDerivAt.scomp (g₁ := fun u => pairing Z F A u s) t hq ht'

theorem pairing_slide (hK : IsCompact K) (hZ : Regular K (a ^ 2) Z)
    (hF : ∀ p ∈ interiorBox K (a ^ 2), ContDiffAt ℂ 1 F (Z p))
    (hl : Lift Z K (a ^ 2) slide Prod.fst)
    {A : Amplitude K (a ^ 2)} (ha : Varies A slide Prod.fst) :
    ∃ B : Amplitude K (a ^ 2), ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (pairing Z F A (t ^ 2)) (t ^ 2 • pairing Z F B (t ^ 2) s) s := by
  obtain ⟨B, hB⟩ := pairing_derivative (r := fun e _ => e) hK hZ hF A hl ha
  exact ⟨B, fun t ht s hs =>
    hB (fun _ => t ^ 2) id s (square_mem ht) hs contDiffAt_const contDiffAt_id
      (fun x => (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x)))⟩

/-- Polynomial growth at positive height is enough for the equality
of the two smeared boundary prescriptions. The radial variable is the
square root of the height. -/
theorem curved_boundary (ha : 0 < a) (hK : IsCompact K) (hZ : Regular K (a ^ 2) Z)
    (hF : ∀ p ∈ interiorBox K (a ^ 2), ContDiffAt ℂ 1 F (Z p))
    (hg : Growth Z F K (a ^ 2) N)
    (hr : Lift Z K (a ^ 2) radial (fun _ => 1)) (hs : Lift Z K (a ^ 2) slide Prod.fst)
    {A : Amplitude K (a ^ 2)} (hA : Varies A slide Prod.fst) :
    Tendsto (fun t => pairing Z F A (t ^ 2) 1 - pairing Z F A (t ^ 2) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  difference_tendsto ha (pairing_bound hK hZ hF hg) (pairing_radial hK hZ hF hr)
    A (pairing_slide hK hZ hF hs hA)

/-- Compare the two paths using the physical height itself. -/
theorem boundary_limit (ha : 0 < a) (hK : IsCompact K) (hZ : Regular K (a ^ 2) Z)
    (hF : ∀ p ∈ interiorBox K (a ^ 2), ContDiffAt ℂ 1 F (Z p))
    (hg : Growth Z F K (a ^ 2) N)
    (hr : Lift Z K (a ^ 2) radial (fun _ => 1)) (hs : Lift Z K (a ^ 2) slide Prod.fst)
    {A : Amplitude K (a ^ 2)} (hA : Varies A slide Prod.fst) {l : ℂ}
    (hv : Tendsto (fun e => pairing Z F A e 0) (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    Tendsto (fun e => pairing Z F A e 1) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  have ht : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t h using Real.sqrt_pos.2 h
  have hd := (curved_boundary ha hK hZ hF hg hr hs hA).comp ht
  rw [← zero_add l]
  refine (hd.add hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [Function.comp_apply, Real.sq_sqrt (le_of_lt (show 0 < e from he)), sub_add_cancel]

#check @pairing_radial
#print axioms pairing_radial
#check @pairing_slide
#print axioms pairing_slide
#check @curved_boundary
#print axioms curved_boundary
#check @boundary_limit
#print axioms boundary_limit

end StressTensor.IsingIII.DoubleCone.Boundary
end
