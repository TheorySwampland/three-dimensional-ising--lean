module

public import UniqueCFT.Lattice.Report.Arc.Far.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A strict spectral gap yields the two annular bounds for the
centered even and inversion-odd edge densities respectively. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling Rigidity.Profile Filter
open scoped TensorProduct Classical Topology

theorem Beyond.band {n m : ℕ} {f : Site → ℝ} (h : Beyond (m:ℝ) f) (hn : 2 ≤ n) :
    BandDecay n m f := by
  obtain ⟨s,hs,C,hC,hb⟩ := h
  intro ε hε
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (base_one hn))
  filter_upwards [scale_large hn 2,ht.eventually (eventually_ge_atTop (2^s*C/ε))] with j hj hk
  intro z hz _
  let r := (n:ℝ)^j
  have hr : 0 < r := scale_pos hn j
  have he : 1 ≤ ‖realPoint z‖ := by linarith only [hj,hz]
  have hp : 0 ≤ s := (Nat.cast_nonneg m).trans hs.le
  have hu : ‖realPoint z‖^(-s) ≤ (r/2)^(-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hz (neg_nonpos.mpr hp)
  change 2^s*C/ε ≤ r^(s-(m:ℝ)) at hk
  have hl := (div_le_iff₀' hε).mp hk
  rw [Real.rpow_sub hr,Real.rpow_natCast,← mul_div_assoc,
    le_div_iff₀ (pow_pos hr m)] at hl
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((hb z he).trans
    (mul_le_mul_of_nonneg_left hu hC)) (by positivity)).trans ?_
  rw [Real.rpow_neg (by positivity : 0 ≤ r/2),Real.div_rpow hr.le zero_le_two,
    inv_div,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hr s)]
  exact le_trans (le_of_eq (by ring)) hl

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {L : Local B Y →ₗ[B] Mark B H}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module B (E e)]
    {U : ∀ e, Local B Y →ₗ[B] E e} {M : ∀ e, E e →ₗ[B] Local B Y}

theorem Spectrum.spatial (h : Spectrum b w a q U M)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    {J : Local B Y} {n : ℕ} (hn : 2 ≤ n) {ℓ : Local B Y →ₗ[B] B} {φ ψ : Y → Y}
    (hl : ∀ Z : Local B Y, ℓ Z = 0 → (tableSpin φ).baseChange B Z = Z →
      (∀ e ≤ 1, U e Z = 0) ∧ ((tableInvert ψ).baseChange B Z = -Z → ∀ e ≤ 2, U e Z = 0))
    (hh : ∀ (l : Mark B H →ₗ[ℝ] ℝ) (r : ℝ), 0 ≤ r →
      ∀ e > r, ∀ x, Beyond r (sample L l J (M e x))) :
    SpatialBound n L J ℓ φ ψ := by
  intro l Z h₀ h₁
  obtain ⟨he,ho⟩ := hl Z h₀ h₁
  constructor
  · have ht := h.beyond hL hz hq l he (hh l 1 zero_le_one)
    exact Beyond.band (by simpa only [Nat.cast_one] using ht) hn
  intro hi
  have ht := h.beyond hL hz hq l (ho hi) (hh l 2 zero_le_two)
  exact Beyond.band (by simpa only [Nat.cast_ofNat] using ht) hn

end UniqueCFT.Report.Arc.Far
end
