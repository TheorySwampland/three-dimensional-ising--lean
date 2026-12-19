module

public import StressTensor.IsingIII.RadialSpin.Odd.Density.Exchange
public import UniqueCFT.Conformal.Radial.ProductExchange
import Mathlib.Tactic.Linarith

/-! Replacement in a product projected onto the unit sphere. Each
factor may change its shape and radius inside its own ball. A clipped
exterior reading is an additional bounded factor, including at
order zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial UniqueCFT.Coupling
open RadialSpin.Odd.Density
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r s : ℝ} {n : ℕ} {Y : Config 2 n}

open UniqueCFT.Signed (clip)

/-- Common balls containing all source and target supports. -/
structure Packed (Y : Config 2 n) (s : ℝ) : Prop where
  small : ∀ i, s + radius (Y i) ≤ 1
  apart : ∀ i j, i ≠ j → s + s ≤ radius (Y i - Y j)

theorem Packed.inside (h : Packed Y s) (i : Fin n) :
    insideAt (Y i) s ⊆ inside 1 := by
  rw [← insideAt_zero]
  exact insideAt_subset (by rw [sub_zero]; exact h.small i)

theorem Packed.outside (h : Packed Y s) (i : Fin n) :
    outside 1 ⊆ outsideAt (Y i) s := by
  rw [← outsideAt_zero]
  exact outsideAt_subset (by rw [sub_zero]; exact h.small i)

theorem packed_small (hi : Function.Injective Y) (hy : ∀ i, radius (Y i) < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Packed Y (2*t) := by
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => 2*t) by fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 2*t + radius (Y i) ≤ 1 :=
    eventually_all.mpr fun i => (ht.eventually_le_const (sub_pos.mpr (hy i))).mono
      fun _ hh => le_sub_iff_add_le.mp hh
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2*t+2*t ≤ radius (Y i - Y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ he => False.elim (he hij)
    have hv := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr (hi.ne hij))
    filter_upwards [(ht.add ht).eventually_le_const (by rw [zero_add]; exact hv)]
      with t h using fun _ => h
  filter_upwards [hu,hd] with t h₁ h₂ using ⟨h₁,h₂⟩

variable {f g : Fin n → Ambient μ} {F G : Ambient μ}

/-- Equality against the exterior of each ball implies equality of
the two projected product records. -/
theorem projection_exchange (hy : Packed Y s)
    (hf : ∀ i, Bounded (f i)) (hg : ∀ i, Bounded (g i))
    (lf : ∀ i, f i ∈ localSpace μ (insideAt (Y i) s))
    (lg : ∀ i, g i ∈ localSpace μ (insideAt (Y i) s))
    (hF : F =ᵐ[μ.toMeasure] fun ω => ∏ i, f i ω)
    (hG : G =ᵐ[μ.toMeasure] fun ω => ∏ i, g i ω)
    (he : ∀ i, ∀ X ∈ localSpace μ (outsideAt (Y i) s), ⟪f i,X⟫ = ⟪g i,X⟫) :
    (sphere μ).orthogonalProjectionOnto F = (sphere μ).orthogonalProjectionOnto G := by
  apply ext_inner_left ℝ
  intro u
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def,L2.inner_def]
  simp only [Real.inner_apply]
  refine tendsto_nhds_unique (clip_pair_limit u.val (Lp.memLp F))
    ((clip_pair_limit u.val (Lp.memLp G)).congr fun k => ?_)
  have hw := clip_reading u.val k
  let Z := hw.memLp.toLp _
  let A (p : Fin n → Ambient μ) : Option (Fin n) → Ambient μ
    | none => Z
    | some i => p i
  let U : Option (Fin n) → Set (Point 2)
    | none => inside 1
    | some i => outsideAt (Y i) s
  have hb (p : Fin n → Ambient μ) (hp : ∀ i, Bounded (p i)) (i) : Bounded (A p i) := by
    cases i with
    | none =>
      obtain ⟨C,_,hC⟩ := hw.bound
      refine ⟨C,?_⟩
      filter_upwards [hw.memLp.coeFn_toLp,hC] with ω hw' h
      exact (congrArg abs hw').trans_le h
    | some i => exact hp i
  have hl (p : Fin n → Ambient μ) (hp : ∀ i, p i ∈ localSpace μ (insideAt (Y i) s))
      (i j) (hij : i ≠ j) : A p j ∈ localSpace μ (U i) := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact localSpace_mono μ (hy.inside j) (hp j)
    | some i =>
      cases j with
      | none =>
        refine mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
        have hx := localSpace_mono μ (hy.outside i) (below_outside μ u.property)
        exact ((clip_continuous k).comp_aestronglyMeasurable
          (mem_lpMeas_iff_aestronglyMeasurable.mp hx)).congr hw.memLp.coeFn_toLp.symm
      | some j =>
        exact localSpace_mono μ (separated_ball (hy.apart i j fun h => hij (congrArg some h))) (hp j)
  have hm (p : Fin n → Ambient μ) (P : Ambient μ)
      (hp : P =ᵐ[μ.toMeasure] fun ω => ∏ i, p i ω) :
      integralProduct (A p) = ∫ ω, clip k (u.val ω) * P ω ∂μ.toMeasure := by
    unfold integralProduct
    apply integral_congr_ae
    filter_upwards [hw.memLp.coeFn_toLp,hp] with ω h₁ h₂
    rw [Fintype.prod_option,h₂]
    exact congrArg (· * ∏ i, p i ω) h₁
  rw [← hm g G hG,← hm f F hF]
  symm
  refine integralProduct_exchange (U := U) (hb _ hf) (hb _ hg) (hl _ lf) (hl _ lg) ?_
  rintro (_ | i) X hX
  · rfl
  exact he i X hX

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.Packed
#check @StressTensor.IsingIII.PrimaryField.Packed.inside
#check @StressTensor.IsingIII.PrimaryField.Packed.outside
#check @StressTensor.IsingIII.PrimaryField.packed_small
#check @StressTensor.IsingIII.PrimaryField.projection_exchange

#print axioms StressTensor.IsingIII.PrimaryField.Packed
#print axioms StressTensor.IsingIII.PrimaryField.Packed.inside
#print axioms StressTensor.IsingIII.PrimaryField.Packed.outside
#print axioms StressTensor.IsingIII.PrimaryField.packed_small
#print axioms StressTensor.IsingIII.PrimaryField.projection_exchange
