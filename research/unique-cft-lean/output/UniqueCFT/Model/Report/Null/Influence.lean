module

public import UniqueCFT.Model.Report.Null.Letter
public import UniqueCFT.Lattice.Report.Null.Flux
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conditional mean of any bounded remote magnetic observation
changes superpolynomially little when the inner cube is resampled. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient localSpace outside)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    {B : ℝ}

theorem influence (h : Fixed P i μ n hn Δ K) (hB : 0 < B) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Ambient μ), G ∈ localSpace μ (outside (8*(k:ℝ))) →
      (∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) → ∀ x y : Site → P.menu.A,
      (∀ j ∉ box k, x j = y j) →
      (1+(k:ℝ))^d * |Projection.mean μ K (box (4*k)) x G -
        Projection.mean μ K (box (4*k)) y G| ≤ B * (12/P.menu.floor) := by
  filter_upwards [eventually_ge_atTop 5,(flux_decay d).eventually_le_const zero_lt_one]
    with k hk hd G hG hg x y he
  have hu : G ∈ localSpace μ (outside (4*((2*k:ℕ):ℝ))) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,←mul_assoc,show (4:ℝ)*2 = 8 by norm_num]
    exact hG
  have hv : box k ⊆ box (2*k) := fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega))
  have hs : box (2*(2*k)) ⊆ box (4*k) := by rw [show 2*(2*k) = 4*k by omega]
  let F (z) := Projection.mean μ K (box (4*k)) z G
  have h₁ (j : Site) (hj : j ∈ box (2*k)) (z w : Site → P.menu.A)
      (hz : ∀ l, l ≠ j → z l = w l) :
      |F z - F w| ≤ B * ((12/P.menu.floor) * Gauge.flux k) := by
    simpa only [F,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ))] using
      letter_bound h (by omega : 10 ≤ 2*k) hs hj z w hz G hu hB hg
  have hh := letter_sum h₁ x y (fun j hj => he j (fun h => hj (hv h)))
  have hp := P.menu.pos
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+(k:ℝ))^d)).trans ?_
  calc
    _ = ((1+(k:ℝ))^d * ((box (2*k)).card:ℝ) * Gauge.flux k) * (B * (12/P.menu.floor)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hd

end UniqueCFT.Report.Null
end
