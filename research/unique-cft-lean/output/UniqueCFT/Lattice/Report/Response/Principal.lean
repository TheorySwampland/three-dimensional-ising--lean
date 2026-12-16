module

public import UniqueCFT.Lattice.Report.Response.PredictionBound
public import UniqueCFT.Lattice.Mixing.Ratio
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Extract the leading signed term from two-by-two covariance minors.
The two auxiliary entries are shell predictions, so the determinant
estimate pays one arm on each side. The remote two-point factor cancels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Transfer (shell mem_shell)
open IsingI.BoxHit (density density_pos)
open scoped Topology

/-- Correlation of the exterior variable with the central spin. -/
def central (ν : CriticalState) (H : SpinConfiguration → ℝ) :=
  ∫ σ, spinValue σ 0 * H σ ∂ν.val.toMeasure

/-- A quantitative signed leading term on the original lattice. -/
def Principal (ν : CriticalState) (L : Functional) (b : ℕ) (C ζ : ℝ) : Prop :=
  ∀ (r R : ℕ), 0 < r → b*r ≤ R →
    ∀ (T : Finset Site), (∀ i ∈ T, R ≤ latticeRadius i) →
    ∀ F H : SpinConfiguration → ℝ, SpinLocal (box r) F → SpinLocal T H →
      |spinCov ν F H - L F * central ν H| ≤
        C * ((r : ℝ) / R)^ζ * (arm ν R / arm ν r) * size ν F * size ν H

private theorem cancel_arms {x y z G C D A B t m f g h j u v : ℝ}
    (hG : 0 < G) (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (ht : 0 ≤ t)
    (hm : 0 ≤ m) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hd : m ≤ D * (v / u)^2) (ha : g ≤ A * u) (hb : j ≤ B / v * G)
    (he : |x * G - y * z| ≤ C * t * m * f * g * h * j) :
    |x - y / G * z| ≤ C * D * A * B * t * (v / u) * f * h := by
  apply le_of_mul_le_mul_right _ hG
  conv_lhs => rhs; rw [← abs_of_pos hG]
  rw [← abs_mul, sub_mul, mul_right_comm (y / G), div_mul_cancel₀ _ hG.ne']
  have h₁ := mul_le_mul_of_nonneg_left hd (mul_nonneg hC.le ht)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right h₁ hf) ha hg
    (mul_nonneg ((mul_nonneg (mul_nonneg hC.le ht) hm).trans h₁) hf)
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_right h₂ hh) hb hj
    (mul_nonneg ((mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le ht) hm) hf) hg).trans h₂) hh)
  refine he.trans (h₃.trans_eq ?_)
  field_simp

variable {ν : CriticalState} {L : Functional} {K : ℝ}

theorem Magnetic.principal (hL : Magnetic ν L K) (hdet : SignedDeterminant ν) :
    ∃ (b : ℕ) (C ζ : ℝ), 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧ Principal ν L b C ζ := by
  obtain ⟨b,C,ζ,hb,hc,hζ,hd⟩ := hdet
  obtain ⟨D,hD,hu⟩ := exists_density_ratio_axial ν
  obtain ⟨A,hA,hi⟩ := exists_inner_bound ν
  obtain ⟨m,B,_,hB,ho⟩ := exists_outer_bound ν
  obtain ⟨u,ht,hlim⟩ := hL.cluster
  refine ⟨b,C*D*A*B,ζ,hb,by positivity,hζ,?_⟩
  intro r R hr hR T ht' F H hf hh
  have hlt : r < R := lt_of_lt_of_le (by omega : r < 2*r)
    ((Nat.mul_le_mul_right _ hb).trans hR)
  have hR' := hr.trans hlt
  have hdet' := hd 0 r R hr hR (box r) (T ∪ shell 0 R)
    (fun i h => by rw [sub_zero]; exact mem_box_iff_latticeRadius_le.mp h)
    (fun i h => by
      rcases Finset.mem_union.mp h with hi'|hi'
      · rw [sub_zero]; exact ht' _ hi'
      · exact (mem_shell.mp hi').ge)
  have hd' : density ν R / density ν r ≤ D * (arm ν R / arm ν r)^2 := by
    rw [div_pow,arm_sq,arm_sq]
    exact hu r R hr hR'
  have hv := hlim (box r) F hf
  apply le_of_tendsto ((tendsto_const_nhds (x := spinCov ν F H)).sub
    (hv.mul_const (central ν H))).abs
  filter_upwards [ht.eventually (eventually_ge_atTop (m*R+m*1)),
    ht.eventually (eventually_ge_atTop R)] with y hy hy'
  have he := hdet' F (prediction ν r 0) H (prediction ν R y) hf
    ((prediction_local ν r 0).mono (shell_subset_box _)) (hh.mono Finset.subset_union_left)
    ((prediction_local ν R y).mono Finset.subset_union_right)
  rw [prediction_both ν hlt hr hy', prediction_outer ν hy'
      (fun i h => (mem_box_iff_latticeRadius_le.mp h).trans_lt hlt) hf,
    prediction_inner ν hr (fun i h => hlt.le.trans (ht' i h)) hh] at he
  exact cancel_arms (correlation_pos ν y) (arm_pos ν r) (arm_pos ν R) hc
    (Real.rpow_nonneg (by positivity) ζ)
    (div_nonneg (density_pos ν hR').le (density_pos ν hr).le) (size_nonneg ν F)
    (size_nonneg ν _) (size_nonneg ν H) (size_nonneg ν _) hd' (hi r hr) (ho R hR' y hy) he

end UniqueCFT.Report.Response
end
