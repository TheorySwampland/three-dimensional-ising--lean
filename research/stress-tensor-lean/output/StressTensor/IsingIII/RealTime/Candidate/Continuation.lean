module

public import StressTensor.IsingIII.RealTime.Candidate.Rotation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Local Euclidean covariance follows by holomorphic uniqueness on
the scalar parameter of each coordinate rotation. No common angular
interval over configurations or orders is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Candidate

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology ComplexConjugate

variable {n : ℕ} {i j : Fin 3} {W : Word n} {Y : Config 2 n} {Z : ComplexConfig 2 n}

theorem path_diff (i j r a : Fin 3) (z : ℂ) :
    DifferentiableAt ℂ (fun w => path i j w r a) z := by
  unfold path spin
  split_ifs <;> fun_prop (disch := exact b_ne _)

theorem act_diff (i j : Fin 3) (Z : ComplexConfig 2 n) (z : ℂ) :
    DifferentiableAt ℂ (fun w => act (path i j w) Z) z := by
  refine differentiableAt_pi.mpr fun k => differentiableAt_pi.mpr fun r => ?_
  change DifferentiableAt ℂ (fun w => ∑ a, path i j w r a * Z k a) z
  exact DifferentiableAt.fun_sum fun a _ => (path_diff i j r a z).mul_const _

theorem act_zero (i j : Fin 3) (Z : ComplexConfig 2 n) : act (path i j 0) Z = Z := by
  funext k
  simp [act, path_zero]

theorem TubeLaw.rotate_analytic (h : TubeLaw W) (hZ : Z ∈ forwardTube 2 n)
    (i j a c : Fin 3) :
    AnalyticAt ℂ (fun w => ∑ r, ∑ s, (path i j w r a * path i j w s c) *
      W r s (act (path i j w) Z)) 0 := by
  let U := (fun w => act (path i j w) Z) ⁻¹' forwardTube 2 n
  have hu : U ∈ 𝓝 (0 : ℂ) := (act_diff i j Z 0).continuousAt.preimage_mem_nhds
    ((UniqueCFT.Tube.isOpen_tube n).mem_nhds (by rwa [act_zero]))
  refine DifferentiableOn.analyticAt ?_ hu
  intro w hw
  refine DifferentiableAt.differentiableWithinAt <|
    DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ =>
      ((path_diff i j r a w).mul (path_diff i j s c w)).mul ?_
  exact ((h.holo r s).differentiableAt
    ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hw)).comp w (act_diff i j Z w)

theorem line_punctured (b₀ : ℂ) (hb : b₀ ≠ 0) :
    Tendsto (fun t : ℝ => t * b₀) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have ht : Tendsto (fun t : ℝ => t * b₀) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const b₀
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (ht.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht') hb

theorem TubeLaw.rotate_complex (h : TubeLaw W) (hZ : Z ∈ forwardTube 2 n)
    (hij : i < j) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ a c : Fin 3,
      W a c Z = ∑ r, ∑ s, (path i j w r a * path i j w s c) *
        W r s (act (path i j w) Z) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun c => ?_
  apply (AnalyticAt.frequently_eq_iff_eventually_eq analyticAt_const
    (h.rotate_analytic hZ i j a c)).mp
  apply (line_punctured (b i) (b_ne i)).frequently
  apply Frequently.of_forall
  intro t
  obtain ⟨L, hL, he⟩ := path_proper hij t
  rw [he]
  exact h.lorentz _ hZ L hL a c

theorem TubeLaw.slice_rotate (h : TubeLaw W) (hY : wickRotate (-Y) ∈ forwardTube 2 n)
    (i j : Fin 3) (hij : i < j) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a c : Fin 3, slice W a c Y =
      ∑ r, ∑ s, ((Primary.Frame.rotation i j t r a * Primary.Frame.rotation i j t s c : ℝ) : ℂ) *
        slice W r s (fun k => planeTurn i j t (Y k)) := by
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
  filter_upwards [ht.eventually (h.rotate_complex hY hij)] with t he a c
  rw [slice, he a c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [slice, path_wick hij.ne, Complex.ofReal_mul]
  let v := W r s (wickRotate (-(fun k => planeTurn i j t (Y k))))
  calc
    _ = (path i j t r a * b a) * (path i j t s c * b c) * v := by ring
    _ = _ := by rw [path_mul hij.ne, path_mul hij.ne]; ring

variable {F : Fin 3 → Fin 3 → Config 2 n → ℂ}

/-- Local identification suffices for all four scalar relations. -/
structure ScalarAt (F : Fin 3 → Fin 3 → Config 2 n → ℂ) (Y : Config 2 n) : Prop where
  symmetric : ∀ i j, F i j Y = F j i Y
  trace : ∑ i, F i i Y = 0
  rotate : ∀ i j : Fin 3, i < j → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k l, F k l Y =
    ∑ r, ∑ s, ((Primary.Frame.rotation i j t r k * Primary.Frame.rotation i j t s l : ℝ) : ℂ) *
      F r s (fun a => planeTurn i j t (Y a))
  divergence : ∀ j, ∑ i, deriv (fun t : ℝ => F i j (fun a => Y a - t • axis i)) 0 = 0

theorem turn_tendsto (Y : Config 2 n) {i j : Fin 3} (hij : i ≠ j) :
    Tendsto (fun t : ℝ => fun k => planeTurn i j t (Y k)) (𝓝 0) (𝓝 Y) := by
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun a => ?_
  by_cases hi : a = i
  · subst a
    simp only [planeTurn_i hij]
    simpa using (show Continuous (fun t : ℝ => Real.cos (2*t) * Y k i -
      Real.sin (2*t) * Y k j) by fun_prop).tendsto 0
  by_cases hj : a = j
  · subst a
    simp only [planeTurn_j hij]
    simpa using (show Continuous (fun t : ℝ => Real.sin (2*t) * Y k i +
      Real.cos (2*t) * Y k j) by fun_prop).tendsto 0
  simp only [planeTurn_other hi hj]
  exact tendsto_const_nhds

theorem shift_tendsto (Y : Config 2 n) (i : Fin 3) :
    Tendsto (fun t : ℝ => fun k => Y k - t • axis i) (𝓝 0) (𝓝 Y) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  simpa using (show Continuous (fun t : ℝ => Y k - t • axis i) by fun_prop).tendsto 0

theorem TubeLaw.scalarAt (h : TubeLaw W) (hY : wickRotate (-Y) ∈ forwardTube 2 n)
    (he : ∀ᶠ U in 𝓝 Y, ∀ i j, F i j U = slice W i j U) : ScalarAt F Y := by
  have h₀ := he.self_of_nhds
  constructor
  · intro i j
    rw [h₀, h₀ j, h.slice_symmetric hY]
  · simp_rw [h₀]
    exact h.slice_trace hY
  · intro i j hij
    filter_upwards [h.slice_rotate hY i j hij, (turn_tendsto Y hij.ne).eventually he]
      with t ht hu a c
    rw [h₀, ht]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hu r s]
  · intro j
    refine Eq.trans (b := ∑ i, deriv
      (fun t : ℝ => slice W i j (fun a => Y a - t • axis i)) 0)
      (Finset.sum_congr rfl fun i _ => ?_) (h.slice_divergence hY j)
    apply EventuallyEq.deriv_eq
    filter_upwards [(shift_tendsto Y i).eventually he] with t ht using ht i j

theorem exterior_nhds (hm : StrictMono (fun k => -(Y k 0))) {d : ℝ}
    (hp : ∀ k, d < -(Y k 0)) :
    ∀ᶠ U in 𝓝 Y, StrictMono (fun k => -(U k 0)) ∧ ∀ k, d < -(U k 0) := by
  have hc (i : Fin n) : ContinuousAt (fun U : Config 2 n => -(U i 0)) Y :=
    (show ContinuousAt (fun U : Config 2 n => U i 0) Y from
      ((continuous_apply (0 : Fin 3)).comp (continuous_apply i)).continuousAt).neg
  refine Eventually.and ?_ (eventually_all.mpr fun i => (hc i).eventually (lt_mem_nhds (hp i)))
  suffices hh : ∀ᶠ U in 𝓝 Y, ∀ i j : Fin n, i < j → -(U i 0) < -(U j 0) from
    hh.mono fun _ hu _ _ hij => hu _ _ hij
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i < j
  · filter_upwards [(hc i).eventually_lt (hc j) (hm hij)] with U hU using fun _ => hU
  exact Eventually.of_forall fun _ h => False.elim (hij h)

/-- The unphased vacuum matrix element is identified on the ordered
exterior chamber. The conclusion concerns its Euclidean components. -/
theorem TubeLaw.reading (h : TubeLaw W) (hm : StrictMono (fun k => -(Y k 0)))
    {d : ℝ} (hd : 0 ≤ d) (hp : ∀ k, d < -(Y k 0))
    (he : ∀ U : Config 2 n, StrictMono (fun k => -(U k 0)) → (∀ k, d < -(U k 0)) →
      ∀ i j, F i j U = W i j (wickRotate (-U))) :
    ScalarAt (fun i j U => conj (phase i j) * F i j U) Y := by
  apply h.scalarAt (wick_mem hm (fun i => hd.trans_lt (hp i)))
  filter_upwards [exterior_nhds hm hp] with U hU i j
  rw [he U hU.1 hU.2, slice, b_conj_phase]

#check @StressTensor.IsingIII.RealTime.Candidate.path_diff
#check @StressTensor.IsingIII.RealTime.Candidate.act_diff
#check @StressTensor.IsingIII.RealTime.Candidate.act_zero
#check @StressTensor.IsingIII.RealTime.Candidate.TubeLaw.rotate_analytic
#check @StressTensor.IsingIII.RealTime.Candidate.line_punctured
#check @StressTensor.IsingIII.RealTime.Candidate.TubeLaw.rotate_complex
#check @StressTensor.IsingIII.RealTime.Candidate.TubeLaw.slice_rotate
#check @StressTensor.IsingIII.RealTime.Candidate.ScalarAt
#check @StressTensor.IsingIII.RealTime.Candidate.turn_tendsto
#check @StressTensor.IsingIII.RealTime.Candidate.shift_tendsto
#check @StressTensor.IsingIII.RealTime.Candidate.TubeLaw.scalarAt
#check @StressTensor.IsingIII.RealTime.Candidate.exterior_nhds
#check @StressTensor.IsingIII.RealTime.Candidate.TubeLaw.reading

#print axioms StressTensor.IsingIII.RealTime.Candidate.path_diff
#print axioms StressTensor.IsingIII.RealTime.Candidate.act_diff
#print axioms StressTensor.IsingIII.RealTime.Candidate.act_zero
#print axioms StressTensor.IsingIII.RealTime.Candidate.TubeLaw.rotate_analytic
#print axioms StressTensor.IsingIII.RealTime.Candidate.line_punctured
#print axioms StressTensor.IsingIII.RealTime.Candidate.TubeLaw.rotate_complex
#print axioms StressTensor.IsingIII.RealTime.Candidate.TubeLaw.slice_rotate
#print axioms StressTensor.IsingIII.RealTime.Candidate.ScalarAt
#print axioms StressTensor.IsingIII.RealTime.Candidate.turn_tendsto
#print axioms StressTensor.IsingIII.RealTime.Candidate.shift_tendsto
#print axioms StressTensor.IsingIII.RealTime.Candidate.TubeLaw.scalarAt
#print axioms StressTensor.IsingIII.RealTime.Candidate.exterior_nhds
#print axioms StressTensor.IsingIII.RealTime.Candidate.TubeLaw.reading

end StressTensor.IsingIII.RealTime.Candidate
end
