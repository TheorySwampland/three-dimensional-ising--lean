module

public import StressTensor.Primary.Frame.Rotation
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Turn.Detect
public import UniqueCFT.Conformal.Radial.Level
import Mathlib.Analysis.SpecificLimits.Basic

/-! The same angular parameter is used for the action on polarizations
and the action on the radial Hilbert space. Any angle splits into a
finite sum of angles in the neighborhood of the local identity. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter Matrix UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {i j : Fin 3}

theorem rotation_add (hij : i ≠ j) (s t : ℝ) :
    Primary.Frame.rotation i j (s + t) =
      Primary.Frame.rotation i j s * Primary.Frame.rotation i j t := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [Primary.Frame.rotation_apply, planeTurn_add hij, ← mulVec_mulVec,
    Primary.Frame.rotation_apply, Primary.Frame.rotation_apply]

private theorem extend_additive {P : ℝ → Prop} (hl : ∀ᶠ s in 𝓝 0, P s)
    (hadd : ∀ s t, P s → P t → P (s + t)) (t : ℝ) : P t := by
  obtain ⟨n, hn, hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually hl)).exists
  have h (m : ℕ) : P ((m : ℝ) * (t / n)) := by
    induction m with
    | zero => simpa only [Nat.cast_zero, zero_mul] using hl.self_of_nhds
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact hadd _ _ ih hs
  simpa only [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')] using h n

theorem rotation_of_eventually {ν : CriticalState} {p : NormalizationTest}
    {a : ℕ → ℝ} {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hij : i ≠ j) (W : Tensor → Space μ)
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ A,
      W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A)) :
    ∀ t A, W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A) := by
  intro angle
  refine extend_additive hl ?_ angle
  intro s t hs ht A
  rw [rotation_add hij, ← TwoPoint.transform_comp, hs, ht, turn_add hμ hij]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {ι : Type*} (V : ι → Space μ)
    (hV : ∀ x : Space μ, (∀ z, ⟪V z, x⟫ = 0) → x = 0)
    {W : Tensor →ₗ[ℝ] Space μ}

include hV

/-- A test-dependent small-angle identity on any fixed energy level
determines the full rotation action on that level. -/
theorem rotation_of_local_mode {d : ℝ} (hm : ∀ A, Mode hcf.1 d (W A))
    (hl : ∀ z (i j : Fin 3), i < j → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ A,
      ⟪V z, W A⟫ = ⟪turn hμ i j t (V z), W (transform (Primary.Frame.rotation i j t) A)⟫) :
    ∀ i j : Fin 3, i < j → ∀ t A,
      W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A) := by
  let := finite_level hμ hcf.1 d
  obtain ⟨s, hs⟩ := finite_detection (level hcf.1 d) V hV
  intro i j hij
  refine rotation_of_eventually hμ hij.ne W ?_
  filter_upwards [(eventually_all_finset s).mpr fun z _ => hl z i j hij] with t ht A
  let B := transform (Primary.Frame.rotation i j t) A
  have hb : Mode hcf.1 d (turn hμ i j (-t) (W B)) :=
    ((hm B).reflect_mode hμ _).reflect_mode hμ _
  have he : W A - turn hμ i j (-t) (W B) = 0 := by
    apply hs _ (Submodule.sub_mem _ ((mem_level_iff hμ hcf).mpr (hm A))
      ((mem_level_iff hμ hcf).mpr hb))
    intro z hz
    rw [inner_sub_right, ← (turn hμ i j t).inner_map_map (V z) (turn hμ i j (-t) (W B)),
      ← turn_add hμ hij.ne, add_neg_cancel, turn_zero]
    exact sub_eq_zero.mpr (ht z hz A)
  change W B = turn hμ i j t (W A)
  rw [sub_eq_zero.mp he, ← turn_add hμ hij.ne, add_neg_cancel, turn_zero]

/-- In particular the stress polarization transforms under all coordinate rotations. -/
theorem rotation_of_local (hm : ∀ A, Mode hcf.1 3 (W A))
    (hl : ∀ z (i j : Fin 3), i < j → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ A,
      ⟪V z, W A⟫ = ⟪turn hμ i j t (V z), W (transform (Primary.Frame.rotation i j t) A)⟫) :
    ∀ i j : Fin 3, i < j → ∀ t A,
      W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A) :=
  rotation_of_local_mode hμ hcf V hV hm hl

end StressTensor.IsingIII.RadialSpin.Intrinsic
