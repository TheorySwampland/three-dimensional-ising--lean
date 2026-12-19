module

public import StressTensor.IsingIII.RealTime.Continuation.Identity
public import StressTensor.IsingIII.RealTime.Candidate.Continuation
public import StressTensor.IsingIII.RealTime.Candidate.Boundary
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Each Wick rotation gives an identity on a real segment through
zero. The physical one-parameter subgroup lies inside the tube for all
real group parameters. Analyticity along this connected line transports
the germ to every boost or spatial rotation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Continuation

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology ComplexConjugate

open QFTInfra.OsterwalderSchraderAxiom
open Candidate (act liftMatrix properMatrix act_mem act_differentiable path path_mul
  path_diff act_diff path_proper b b_ne b_conj_phase)
open UniqueCFT.Diamond (boostMatrix boostMatrix_proper)
open UniqueCFT.GNS.Spectrum

variable {n : ℕ} {W : Candidate.Word n} {Y : Config 2 n} {i j : Fin 3}

def wick (W : Candidate.Word n) (a c : Fin 3) (Y : Config 2 n) :=
  conj (phase a c) * W a c (wickRotate Y)

def WickRotates (W : Candidate.Word n) : Prop :=
  ∀ Y ∈ orderedPositiveTimeRegion 2 n, ∀ i j : Fin 3, i < j →
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a c : Fin 3, wick W a c Y =
      ∑ r, ∑ s, ((Primary.Frame.rotation i j t r a * Primary.Frame.rotation i j t s c : ℝ) : ℂ) *
        wick W r s (fun k => planeTurn i j t (Y k))

def pull (W : Candidate.Word n) (L : Matrix (Fin 3) (Fin 3) ℂ)
    (a c : Fin 3) (Z : ComplexConfig 2 n) : ℂ :=
  ∑ r, ∑ s, (L r a * L s c) * W r s (act L Z)

def Covariant (W : Candidate.Word n) (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ Z ∈ forwardTube 2 n, ∀ a c, W a c Z = pull W (liftMatrix L) a c Z

theorem path_wick (hij : i ≠ j) (t : ℝ) (Y : Config 2 n) :
    act (path i j t) (wickRotate Y) = wickRotate (fun k => planeTurn i j t (Y k)) := by
  have he := Candidate.path_wick hij t (-Y)
  have hu : -(fun k => planeTurn i j t ((-Y) k)) = (fun k => planeTurn i j t (Y k)) := by
    funext k
    simp only [Pi.neg_apply, ← Primary.Frame.rotation_apply, mulVec_neg, neg_neg]
  rwa [neg_neg, hu] at he

theorem WickRotates.germ (h : WickRotates W) (hY : Y ∈ orderedPositiveTimeRegion 2 n)
    (hij : i < j) :
    ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), ∀ a c,
      W a c (wickRotate Y) = pull W (path i j t) a c (wickRotate Y) := by
  filter_upwards [h Y hY i j hij] with t ht a c
  apply mul_left_cancel₀ (mul_ne_zero (b_ne a) (b_ne c))
  have he := ht a c
  simp only [wick, ← b_conj_phase] at he
  rw [he, pull, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.ofReal_mul, path_wick hij.ne]
  let v := W r s (wickRotate (fun k => planeTurn i j t (Y k)))
  symm
  calc
    _ = (path i j t r a * b a) * (path i j t s c * b c) * v := by ring
    _ = _ := by rw [path_mul hij.ne, path_mul hij.ne]; ring

theorem pull_path_analytic (hW : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n))
    {Z : ComplexConfig 2 n} {z : ℂ} (hz : act (path i j z) Z ∈ forwardTube 2 n)
    (a c : Fin 3) : AnalyticAt ℂ (fun w => pull W (path i j w) a c Z) z := by
  let U := (fun w => act (path i j w) Z) ⁻¹' forwardTube 2 n
  have hu : U ∈ 𝓝 z := (act_diff i j Z z).continuousAt.preimage_mem_nhds
    ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hz)
  unfold pull
  refine DifferentiableOn.analyticAt ?_ hu
  intro w hw
  refine DifferentiableAt.differentiableWithinAt <|
    DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ =>
      ((path_diff i j r a w).mul (path_diff i j s c w)).mul ?_
  exact ((hW r s).differentiableAt
    ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hw)).comp w (act_diff i j Z w)

theorem WickRotates.line (h : WickRotates W)
    (hW : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n))
    (hY : Y ∈ orderedPositiveTimeRegion 2 n) (hij : i < j) (t : ℝ) (a c : Fin 3) :
    W a c (wickRotate Y) = pull W (path i j (t * b i)) a c (wickRotate Y) := by
  let p := fun s : ℝ => (s : ℂ) * b i
  have hc : IsPreconnected (Set.range p) :=
    isPreconnected_range (Complex.continuous_ofReal.mul continuous_const)
  have h₀ : (0 : ℂ) ∈ Set.range p := ⟨0, by simp [p]⟩
  have ha : AnalyticOnNhd ℂ (fun w => pull W (path i j w) a c (wickRotate Y)) (Set.range p) := by
    rintro _ ⟨s,rfl⟩
    refine pull_path_analytic hW ?_ a c
    obtain ⟨L,hL,he⟩ := path_proper hij s
    unfold p
    rw [he]
    exact act_mem (properMatrix L hL) (IsingI.wickRotate_mem_forwardTube hY)
  have hi : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      W a c (wickRotate Y) = pull W (path i j z) a c (wickRotate Y) := by
    have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
      simpa only [mul_one] using Candidate.line_punctured 1 one_ne_zero
    apply ht.frequently
    have hg : ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ),
        W a c (wickRotate Y) = pull W (path i j t) a c (wickRotate Y) :=
      ((h.germ hY hij).mono fun _ hs => hs a c).filter_mono nhdsWithin_le_nhds
    exact hg.frequently
  exact (analyticOnNhd_const (v := W a c (wickRotate Y))).eqOn_of_preconnected_of_frequently_eq
    ha hc h₀ hi (Set.mem_range_self t)

theorem pull_holo (hW : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n))
    {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsProperOrthochronous L) (a c : Fin 3) :
    DifferentiableOn ℂ (pull W (liftMatrix L) a c) (forwardTube 2 n) := by
  unfold pull
  refine DifferentiableOn.fun_sum fun r _ => DifferentiableOn.fun_sum fun s _ => ?_
  exact (differentiableOn_const _).mul ((hW r s).comp
    (act_differentiable _).differentiableOn (fun _ hz => act_mem (properMatrix L hL) hz))

theorem WickRotates.generator (h : WickRotates W)
    (hW : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n))
    (hij : i < j) (t : ℝ) {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsProperOrthochronous L)
    (he : path i j (t * b i) = liftMatrix L) : Covariant W L := by
  intro Z hZ a c
  refine eq_of_wick (hW a c) (pull_holo hW hL a c) (fun Y hY => ?_) Z hZ
  rw [← he]
  exact h.line hW hY hij t a c

theorem WickRotates.boost (h : WickRotates W)
    (hW : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n))
    (k : Fin 2) (t : ℝ) : Covariant W (boostMatrix k t) := by
  refine h.generator hW (Fin.succ_pos k) (t/2) (boostMatrix_proper k t) ?_
  rw [show b 0 = Complex.I from rfl, Candidate.path_boost, show 2*(t/2) = t by ring]

theorem WickRotates.spatial (h : WickRotates W)
    (hW : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n))
    (t : ℝ) : Covariant W (SpatialRotation.matrix (Circle.exp t)) := by
  refine h.generator hW (show (1 : Fin 3) < 2 by decide) (-t/2) (SpatialRotation.proper _) ?_
  rw [show b 1 = 1 by simp [b], mul_one, Candidate.path_spatial, show -(2*(-t/2)) = t by ring]

#check @StressTensor.IsingIII.RealTime.Continuation.wick
#check @StressTensor.IsingIII.RealTime.Continuation.WickRotates
#check @StressTensor.IsingIII.RealTime.Continuation.pull
#check @StressTensor.IsingIII.RealTime.Continuation.Covariant
#check @StressTensor.IsingIII.RealTime.Continuation.path_wick
#check @StressTensor.IsingIII.RealTime.Continuation.WickRotates.germ
#check @StressTensor.IsingIII.RealTime.Continuation.pull_path_analytic
#check @StressTensor.IsingIII.RealTime.Continuation.WickRotates.line
#check @StressTensor.IsingIII.RealTime.Continuation.pull_holo
#check @StressTensor.IsingIII.RealTime.Continuation.WickRotates.generator
#check @StressTensor.IsingIII.RealTime.Continuation.WickRotates.boost
#check @StressTensor.IsingIII.RealTime.Continuation.WickRotates.spatial

#print axioms StressTensor.IsingIII.RealTime.Continuation.wick
#print axioms StressTensor.IsingIII.RealTime.Continuation.WickRotates
#print axioms StressTensor.IsingIII.RealTime.Continuation.pull
#print axioms StressTensor.IsingIII.RealTime.Continuation.Covariant
#print axioms StressTensor.IsingIII.RealTime.Continuation.path_wick
#print axioms StressTensor.IsingIII.RealTime.Continuation.WickRotates.germ
#print axioms StressTensor.IsingIII.RealTime.Continuation.pull_path_analytic
#print axioms StressTensor.IsingIII.RealTime.Continuation.WickRotates.line
#print axioms StressTensor.IsingIII.RealTime.Continuation.pull_holo
#print axioms StressTensor.IsingIII.RealTime.Continuation.WickRotates.generator
#print axioms StressTensor.IsingIII.RealTime.Continuation.WickRotates.boost
#print axioms StressTensor.IsingIII.RealTime.Continuation.WickRotates.spatial

end StressTensor.IsingIII.RealTime.Continuation
end
