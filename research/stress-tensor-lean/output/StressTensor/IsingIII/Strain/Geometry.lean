module

public import StressTensor.IsingIII.Strain.Window
public import StressTensor.IsingIII.Strain.Basic
import StressTensor.IsingIII.Strain.Cone
import StressTensor.IsingIII.Strain.Rigidity
import StressTensor.Joint.Spacing
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! One open set of centers and one direction work for every finite
array. The sign, relative window width and response bound are all fixed
before the number of centers or their spacing is chosen. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Strain

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Shear.Fusion (transport transport_apply)
open scoped Topology

structure Region (Δ : ℝ) (v : Fin 3 → RealTest) where
  p : Point 2
  e : Point 2
  δ : ℝ
  ρ : ℝ
  d : ℝ
  c : ℝ
  unit : radius e = 1
  open_radius : 0 < δ
  width : 0 < ρ
  narrow : ρ < 1 / 2
  within : ρ < δ
  sign : d = 1 ∨ d = -1
  positive : 0 < c
  lower : ∀ y u : Point 2, dist y p < δ → dist u e < δ → ∀ s : ℝ, 0 < s → s < δ →
    c ≤ d * rate Δ v (y + s • u) y

variable {Δ s : ℝ} {v : Fin 3 → RealTest} {p x y : Point 2}

/-- The chosen radius is strictly smaller than both the directional
tolerance and the width that would allow the two windows to touch. -/
theorem exists_region (hΔ : 0 < Δ) (hv : IsCompactFamily v) (hn : v ≠ 0) :
    Nonempty (Region Δ v) := by
  obtain ⟨p,e,he,hne⟩ := exists_slope hv hn
  obtain ⟨δ,d,c,hδ,hd,hc,hcone⟩ := exists_cone hΔ he hne
  obtain ⟨ρ,hρ,hr⟩ := exists_between (lt_min (half_pos one_pos) hδ)
  exact ⟨⟨p,e,δ,ρ,d,c,he,hδ,hρ,(lt_min_iff.mp hr).1,(lt_min_iff.mp hr).2,hd,hc,hcone⟩⟩

namespace Region

variable (R : Region Δ v)

theorem centers (m : ℕ) :
    ∃ b : Fin m → Point 2, Function.Injective b ∧ ∀ i, dist (b i) R.p < R.δ / 2 := by
  let a := Set.Infinite.natEmbedding _ (Set.Ioo_infinite (half_pos R.open_radius))
  have hn : R.e ≠ 0 := by
    intro h
    have he := R.unit
    norm_num [h, radius] at he
  refine ⟨fun i => R.p + (a i.val).val • R.e, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (a.injective (Subtype.ext (smul_left_injective ℝ hn (add_left_cancel hij))))
  intro i
  obtain ⟨hi,hi'⟩ := (a i.val).property
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hi.le]
  exact (mul_le_of_le_one_right hi.le
    ((UniqueCFT.norm_le_euclidean_radius _).trans_eq R.unit)).trans_lt hi'

private theorem opposite : radius (-R.e) = 1 := by
  simpa only [radius, Pi.neg_apply, neg_sq] using R.unit

private theorem near {e : Point 2} (he : radius e = 1) (hs : 0 < s)
    (hx : x ∈ tsupport ⇑(transport p hs (window R.ρ e))) : dist x p ≤ s := by
  have hb := window_norm R.width R.narrow he (transport_support hs hx)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_le_iff₀ hs, mul_one] at hb
  rwa [dist_eq_norm]

/-- The bound holds at every pair of points of the two closed supports,
uniformly for all centers in the inner ball. -/
theorem on_windows (hp : dist p R.p < R.δ / 2) (hs : 0 < s) (hs' : s < R.δ / 2)
    (hx : x ∈ tsupport ⇑(transport p hs (window R.ρ R.e)))
    (hy : y ∈ tsupport ⇑(transport p hs (window R.ρ (-R.e)))) :
    R.c ≤ R.d * rate Δ v x y := by
  have hnear : dist y R.p < R.δ :=
    (dist_triangle y p R.p).trans_lt ((add_lt_add
      ((R.near R.opposite hs hy).trans_lt hs') hp).trans_eq (add_halves _))
  have hu := (window_direction R.width (transport_support hs hx)
    (transport_support hs hy)).trans_lt R.within
  have h := R.lower y _ hnear hu s hs (hs'.trans (half_lt_self R.open_radius))
  rw [smul_sub, smul_inv_smul₀ hs.ne', smul_inv_smul₀ hs.ne',
    sub_sub_sub_cancel_right, add_sub_cancel] at h
  exact h

/-- Both windows lie in the same closed ball of radius s. -/
theorem support_subset (p : Point 2) (hs : 0 < s) :
    tsupport ⇑(transport p hs (window R.ρ R.e)) ∪
      tsupport ⇑(transport p hs (window R.ρ (-R.e))) ⊆ Metric.closedBall p s := by
  rintro z (hz | hz)
  · exact Metric.mem_closedBall.mpr (R.near R.unit hs hz)
  exact Metric.mem_closedBall.mpr (R.near R.opposite hs hz)

/-- After fixing any finite array of distinct centers, one small scale
separates all the pairs from one another. -/
theorem eventually_disjoint {m : ℕ} {b : Fin m → Point 2} (hb : Function.Injective b) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ hs : 0 < s, ∀ i j : Fin m, i ≠ j →
      Disjoint (tsupport ⇑(transport (b i) hs (window R.ρ R.e)) ∪
        tsupport ⇑(transport (b i) hs (window R.ρ (-R.e))))
        (tsupport ⇑(transport (b j) hs (window R.ρ R.e)) ∪
        tsupport ⇑(transport (b j) hs (window R.ρ (-R.e)))) := by
  filter_upwards [Joint.eventually_apart hb] with s hsep hs i j hij
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have hi := Metric.mem_closedBall.mp (R.support_subset _ hs hz)
  have hj := Metric.mem_closedBall.mp (R.support_subset _ hs hz')
  rw [dist_comm] at hi
  linarith only [hi,hj,dist_triangle (b i) z (b j),hsep i j hij]

end Region
end StressTensor.IsingIII.Strain
end
