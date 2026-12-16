module

public import UniqueCFT.Lattice.Strip.Window.Single.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single local representative for the weak limit of bounded disk
insertions, tested against all distant samples on either side of the
plane. Neither side of the test is required to lie in positive time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open UniqueCFT.Transfer (bulkMap Samples proxyBall normalize_le local_cylinder_dense)
open Coupling (law localField localField_le planeLift)
open Entropy.Transfer Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    (z : ℂ) {h : ℝ} (hh : 0 < h)

abbrev remote (z : ℂ) (h : ℝ) : Set Sharp.Position := {x | 7 * h ≤ dist x (planeLift z)}

open UniqueCFT.Transfer.Disk (radius center center_close)

private theorem far_radius {b : ℝ} (hb : 0 < b) (hs : b ≤ h) (j : Site)
    (hj : latticePoint b j ∈ remote z h) :
    3 * UniqueCFT.Transfer.Disk.radius b h ≤ latticeRadius
      (j - planeEmbed (UniqueCFT.Transfer.Disk.center b z)) := by
    have hn : b * (radius b h : ℝ) ≤ 2 * h :=
      (le_div_iff₀' hb).mp (Nat.floor_le (div_nonneg (by linarith) hb.le))
    have hd : 7*h ≤ dist (latticePoint b j) (Narrow.Germ.lift z) := hj
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_right₀ hb).mp
    rw [← Observation.site_distance hb, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hs, center_close hb z, hn, hd,
      dist_triangle (latticePoint b j) (latticePoint b (planeEmbed (center b z))) (Narrow.Germ.lift z)]

open UniqueCFT.Transfer.Disk (inside zone)

variable {W G : ℕ → SpinConfiguration → ℝ} {K L : ℝ}
    {k : ℕ → ℕ} {v u : Lp ℝ 2 μ.toMeasure} {H : ℕ → Finset Site}

include hh in
private theorem weak_direction (hk : StrictMono k)
    (hw : ∀ n, SpinLocal (inside a z h n) (W n))
    (hb : ∀ n σ, |W n σ| ≤ 1)
    (hs : ∀ n, ∀ i ∈ H n, latticePoint (a n) i ∈ remote z h)
    (lg : ∀ n, SpinLocal (H n) (G n)) (bg : ∀ n τ, |G n τ| ≤ 1)
    (hg : Samples r G u)
    (ht : Tendsto (fun j => ∫ σ, W (k j) σ * G (k j) σ ∂ν.val.toMeasure)
      atTop (𝓝 ⟪v,u⟫)) : Direction (lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure) 1 v u := by
  let d := zone r.limit.1 z hh
  have he : ∀ᶠ n in atTop, ∀ j ∈ H n, d.R n ≤ latticeRadius (j - d.o n) :=
    (r.limit.1.2.eventually_le_const hh).mono fun n hn j hj =>
      far_radius z (r.limit.1.1 n) hn j (hs n j hj)
  obtain ⟨_, w, hu, hw'⟩ := hg
  apply Direction.moving_unit (hu.comp hk.tendsto_atTop)
  intro δ hδ
  have hq := r.local_proxy d.inside d.ho d.hx d.hy d.hr d.hR d.hi he hw lg hb bg hw' (half_pos hδ)
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hδ), hk.tendsto_atTop.eventually hq]
    with j hj hq'
  obtain ⟨b, hN, bn, bt⟩ := hq'
  refine ⟨b, hN, bn, ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hj
  exact (abs_sub_le _ _ _).trans ((add_le_add hj.le bt).trans_eq (add_halves _))

include hh in
theorem local_weak_bounded (W : ℕ → SpinConfiguration → ℝ)
    (hw : ∀ n, SpinLocal (inside a z h n) (W n)) (hb : ∀ n σ, |W n σ| ≤ K) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure,
      ‖w‖ ≤ |K| + 1 ∧ ∀ {G : ℕ → SpinConfiguration → ℝ} {u : Lp ℝ 2 μ.toMeasure},
      Samples r G u → u ∈ lpMeas ℝ ℝ (localField (remote z h)) 2 μ.toMeasure →
      Tendsto (fun j => ∫ σ, W (k j) σ * G (k j) σ ∂ν.val.toMeasure) atTop (𝓝 ⟪w,u⟫) := by
  obtain ⟨k, hk, v, ht⟩ := weak r W (fun n => UniqueCFT.Transfer.Reads.measurable (hw n)) hb
  have : Fact (localField (proxyBall z h) ≤ (inferInstance : MeasurableSpace TemperedField)) :=
    ⟨localField_le _⟩
  have hK : 0 < |K| + 1 := by positivity
  have hd : ∀ x ∈ UniqueCFT.Transfer.cylinderSet μ (remote z h),
      Direction (lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure) (|K| + 1) v x := by
    rintro x ⟨m, f, B, C, h₁, h₂, h₃, h₄⟩
    obtain ⟨T, F, y, hs, lf, bf, hy, he⟩ := r.cylinder f h₁ h₂ h₃ h₄
    have hf : Samples r F x := ⟨fun n => UniqueCFT.Transfer.Reads.measurable (lf n), y, hy, he⟩
    have hC : 0 < |C| + 1 := by positivity
    apply Direction.of_normalized hK hC
    refine weak_direction r z hh hk (W := UniqueCFT.Transfer.normalize (|K|+1) W)
      (fun n σ τ e => congrArg ((|K|+1)⁻¹ * ·) (hw n σ τ e))
      (fun n σ => normalize_le hK ((hb n σ).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one)))) hs
      (fun n σ τ e => congrArg ((|C|+1)⁻¹ * ·) (lf n σ τ e))
      (fun n σ => normalize_le hC ((bf n σ).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one)))) (hf.normalize _) ?_
    rw [real_inner_smul_left]
    refine ((ht (hf.normalize (|C|+1))).const_mul ((|K|+1)⁻¹)).congr fun j => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun _ => (mul_assoc _ _ _).symm
  obtain ⟨w, he, hn, hw'⟩ :=
    directional_representative hK.le (local_cylinder_dense μ (remote z h)) hd
  refine ⟨k, hk, w, he, hn, ?_⟩
  intro G u hs hu
  rw [hw' u hu]
  exact ht hs

include hh in
theorem local_weak (W : ℕ → SpinConfiguration → ℝ)
    (hw : ∀ n, SpinLocal (inside a z h n) (W n)) (hb : ∀ n σ, |W n σ| ≤ K) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure,
      ∀ {G : ℕ → SpinConfiguration → ℝ} {u : Lp ℝ 2 μ.toMeasure},
      Samples r G u → u ∈ lpMeas ℝ ℝ (localField (remote z h)) 2 μ.toMeasure →
      Tendsto (fun j => ∫ σ, W (k j) σ * G (k j) σ ∂ν.val.toMeasure) atTop (𝓝 ⟪w,u⟫) := by
  obtain ⟨k, hk, w, he, _, ht⟩ := local_weak_bounded r z hh W hw hb
  exact ⟨k, hk, w, he, ht⟩


end Single

end UniqueCFT.StripWindow
end
