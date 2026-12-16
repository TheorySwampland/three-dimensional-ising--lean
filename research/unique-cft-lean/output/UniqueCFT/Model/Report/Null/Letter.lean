module

public import UniqueCFT.Model.Report.Null.Box
public import UniqueCFT.Lattice.Report.Null.Letter
public import UniqueCFT.Lattice.Report.Projection.Variation
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Single-letter influence on the full exterior magnetic record.
Approximate a bounded measurable field test by bounded continuous
cylinders. Each cylinder uses only spins outside the translated shell
around the modified letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Lift Filter Projection
open UniqueCFT.Radial (Ambient localSpace)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    {k s : ℕ} {j : Site} {S : Finset Site} {B : ℝ}

private theorem letter_radius (z : Point 2) : radius z ≤ 2 * ‖z‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, ‖z‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg ‖z‖]

theorem region_radius (hk : 10 ≤ k) (hs : 0 < s)
    (hj : j ∈ Gauge.region s (box (k+k/2))) :
    radius (latticePoint (s:ℝ)⁻¹ j) ≤ 4*(k:ℝ) := by
  obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp hj
  have ht := (Seam.cell_bounds he).1
  have hl := mem_box_iff_latticeRadius_le.mp hz
  have h₁ := Nat.mul_le_mul_left s (show 2*latticeRadius z + 1 ≤ 4*k by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm s 2] at h₁
  refine (letter_radius _).trans ?_
  rw [Annulus.physical_norm (by positivity),mul_left_comm,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast ht.trans h₁

theorem window_letter (h : Lift.Fixed P i μ n hn Δ K)
    (hk : 10 ≤ k) (hs : box (2*k) ⊆ S) (hj : j ∈ box k)
    (x y : Site → P.menu.A) (hxy : ∀ l, l ≠ j → x l = y l)
    {F : TemperedField → ℝ} (hF : Coupling.Reserve.Window (Radial.outside (4*(k:ℝ))) F)
    (hB : 0 ≤ B) (hb : ∀ X, |F X| ≤ B) {G : Ambient μ} (hG : G =ᵐ[μ.toMeasure] F) :
    |mean μ K S x G - mean μ K S y G| ≤ B * ((12/P.menu.floor) * Gauge.flux (k/2)) := by
  obtain ⟨r,_,_,hL⟩ := h.support
  obtain ⟨s,W,_,_,he⟩ := h.realized
  obtain ⟨g,rfl⟩ := hF.bounded
  refine le_of_tendsto' (((mixed_mean hL he S x g hG).sub (mixed_mean hL he S y g hG)).abs)
    (fun m => ?_)
  have ht : box (k+k/2) ⊆ S := fun _ hz =>
    hs (mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hz).trans (by omega)))
  have hpos := (W m).pos
  obtain ⟨T,hT,hg⟩ := hF.spin ν p (show 0 < (s m : ℝ)⁻¹ by positivity)
  exact spin_letter (W m) x y hj ht hxy
    (Finset.disjoint_left.mpr fun e he₁ he₂ =>
      (region_radius hk hpos he₂).not_gt (hT e he₁)) hg hB (fun _ => hb _)

theorem letter_bound (h : Lift.Fixed P i μ n hn Δ K)
    (hk : 10 ≤ k) (hs : box (2*k) ⊆ S) (hj : j ∈ box k)
    (x y : Site → P.menu.A) (hxy : ∀ l, l ≠ j → x l = y l)
    (G : Ambient μ) (hG : G ∈ localSpace μ (Radial.outside (4*(k:ℝ))))
    {B : ℝ} (hB : 0 < B) (hb : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) :
    |mean μ K S x G - mean μ K S y G| ≤ B * ((12/P.menu.floor) * Gauge.flux (k/2)) := by
  obtain ⟨r,_,_,hL⟩ := h.support
  obtain ⟨v,hv,hw⟩ := clip_window hB.le hG hb
  rw [mean_eq hL S x hG,mean_eq hL S y hG,← inner_sub_left]
  refine le_of_tendsto' ((tendsto_const_nhds.inner (𝕜 := ℝ) hv).abs) (fun m => ?_)
  obtain ⟨F,hF,hb',he⟩ := hw m
  have hl := window_local hF he
  rw [inner_sub_left,← mean_eq hL S x hl,← mean_eq hL S y hl]
  exact window_letter h hk hs hj x y hxy hF hB.le hb' he

theorem letter (h : Lift.Fixed P i μ n hn Δ K)
    (hk : 10 ≤ k) (hs : box (2*k) ⊆ S) (hj : j ∈ box k)
    (x y : Site → P.menu.A) (hxy : ∀ l, l ≠ j → x l = y l)
    (G : Ambient μ) (hG : G ∈ localSpace μ (Radial.outside (4*(k:ℝ))))
    (hb : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ 1) :
    |mean μ K S x G - mean μ K S y G| ≤ (12/P.menu.floor) * Gauge.flux (k/2) := by
  simpa only [one_mul] using letter_bound h hk hs hj x y hxy G hG zero_lt_one hb

end UniqueCFT.Report.Null
end
