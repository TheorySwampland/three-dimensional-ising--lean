module

public import StressTensor.IsingIII.RealTime.Pinch.Single

/-! Positive heat at both ends makes the double band expansion
absolutely summable in operator norm, uniformly in the spatial point.
Thus every compression satisfies the strong continuity and boundedness
needed for removal of the spacetime window. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Pinch

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2} {s t : ℝ}
    {P : PointMatrix R} {A : Place → GNS.space R →L[ℂ] GNS.space R}

def weight (s : ℝ) (m : ℕ) := 1 / ((m : ℝ) + 1)^2 * (1 + 6 / s)^5

theorem weight_nonneg (hs : 0 < s) (m : ℕ) : 0 ≤ weight s m := by
  unfold weight
  positivity

theorem weight_summable (s : ℝ) : Summable (weight s) :=
  Band.cost_summable.mul_right _

theorem heat_tail (hs : 0 < s) (ξ : GNS.space R) (m : ℕ) :
    tailWeight ((timeHeat R).T s ξ) m ≤ weight s m * ‖ξ‖ := by
  have hx : Smooth R ((timeHeat R).T s ξ) := smooth_heat (spectrum R) hs ξ
  have hb := Band.heat_power_bound (spectrum R) hs 5 ξ
  norm_num at hb
  refine (Band.absolute_point (spectrum R) hx 3 m).trans ?_
  rw [weight, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def major (P : PointMatrix R) (s t : ℝ) (p : ℕ × ℕ) :=
  P.cost * (weight s p.1 * weight t p.2)

theorem major_nonneg (P : PointMatrix R) (hs : 0 < s) (ht : 0 < t) (p : ℕ × ℕ) :
    0 ≤ major P s t p :=
  mul_nonneg P.nonneg (mul_nonneg (weight_nonneg hs _) (weight_nonneg ht _))

theorem major_summable (P : PointMatrix R) (hs : 0 < s) (ht : 0 < t) :
    Summable (major P s t) :=
  ((weight_summable s).mul_of_nonneg (weight_summable t)
    (weight_nonneg hs) (weight_nonneg ht)).mul_left _

def entry (P : PointMatrix R) (s t : ℝ) (p : ℕ × ℕ) (y : Place) :
    GNS.space R →L[ℂ] GNS.space R :=
  (Transverse.E R s).comp ((P.block y p.1 p.2).comp (Transverse.E R t))

theorem entry_inner (P : PointMatrix R) (hs : 0 < s) (t : ℝ) (p : ℕ × ℕ) (y : Place)
    (ξ η : GNS.space R) :
    ⟪ξ, entry P s t p y η⟫_ℂ =
      P.term ((timeHeat R).T s ξ) ((timeHeat R).T t η) p (y,0) := by
  rw [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Transverse.E_inner hs.le, Transverse.E_real, P.term_eq]
  simp only [neg_zero, (evolution R).zero, one_apply_eq_self]

theorem entry_bound (P : PointMatrix R) (hs : 0 < s) (ht : 0 < t) (p : ℕ × ℕ) (y : Place) :
    ‖entry P s t p y‖ ≤ major P s t p := by
  apply opNorm_of_matrix (major_nonneg P hs ht p)
  intro ξ η
  rw [entry_inner P hs]
  refine (P.term_bound _ _ _ _).trans ?_
  unfold PointMatrix.envelope
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (heat_tail hs ξ p.1) (heat_tail ht η p.2) (tailWeight_nonneg _ p.2)
      (mul_nonneg (weight_nonneg hs _) (norm_nonneg _))) P.nonneg).trans_eq ?_
  unfold major
  ring

theorem entry_sum (P : PointMatrix R) (hs : 0 < s) (ht : 0 < t) (y : Place)
    (ξ : GNS.space R) : Summable (fun p => ‖entry P s t p y ξ‖) :=
  ((major_summable P hs ht).mul_right ‖ξ‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => (entry P s t p y).le_of_opNorm_le (entry_bound P hs ht p y) ξ)

theorem expansion (hs : 0 < s) (ht : 0 < t) (he : P.Compression s t A)
    (y : Place) (ξ : GNS.space R) :
    A y ξ = ∑' p, entry P s t p y ξ := by
  refine ext_inner_left ℂ fun η => ?_
  have hz := P.wave_heat hs ht A he η ξ (y,0)
  simp only [neg_zero, (evolution R).zero, one_apply_eq_self, PointMatrix.wave] at hz
  rw [← hz]
  refine Eq.trans ?_ ((innerSL ℂ η).hasSum (entry_sum P hs ht y ξ).of_norm.hasSum).tsum_eq
  exact tsum_congr fun p => (entry_inner P hs t p y η ξ).symm

theorem compression_regular (hs : 0 < s) (ht : 0 < t) (he : P.Compression s t A) :
    (∀ ξ, Continuous (fun y => A y ξ)) ∧ (∀ y, ‖A y‖ ≤ ∑' p, major P s t p) := by
  constructor
  · intro ξ
    simp_rw [expansion hs ht he]
    exact continuous_tsum (f := fun p y => entry P s t p y ξ)
      (fun p => (Transverse.E R s).continuous.comp
        (P.continuous p.1 p.2 (Transverse.E R t ξ)))
      ((major_summable P hs ht).mul_right ‖ξ‖)
      (fun p y => (entry P s t p y).le_of_opNorm_le (entry_bound P hs ht p y) ξ)
  intro y
  apply ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg (major_nonneg P hs ht))
  intro ξ
  rw [expansion hs ht he, ← tsum_mul_right]
  have hu := entry_sum P hs ht y ξ
  exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum
    (fun p => (entry P s t p y).le_of_opNorm_le (entry_bound P hs ht p y) ξ)
    ((major_summable P hs ht).mul_right ‖ξ‖))

theorem compression_tendsto (hs : 0 < s) (ht : 0 < t) (he : P.Compression s t A)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {c : ι → Place} {u : ι → GNS.space R}
    {y : Place} {ξ : GNS.space R}
    (hr : Tendsto r l (𝓝[>] 0)) (hc : Tendsto c l (𝓝 y)) (hu : Tendsto u l (𝓝 ξ)) :
    Tendsto (fun i => sandwich P (window (r i) (c i)) hs ht (u i)) l (𝓝 (A y ξ)) :=
  moving_tendsto hs ht he (compression_regular hs ht he).1
    (compression_regular hs ht he).2 hr hc hu

theorem compression_strong (hs : 0 < s) (ht : 0 < t) (he : P.Compression s t A)
    (y : Place) (ξ : GNS.space R) :
    Tendsto (fun ε => sandwich P (window ε y) hs ht ξ) (𝓝[>] 0) (𝓝 (A y ξ)) :=
  compression_tendsto hs ht he tendsto_id tendsto_const_nhds tendsto_const_nhds

end StressTensor.IsingIII.RealTime.Pinch
end
