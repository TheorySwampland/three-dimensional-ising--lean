module

public import UniqueCFT.Lattice.Report.Null.Letter
public import UniqueCFT.Lattice.Report.Lift.Score
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! The derivative of the finite cylinder ratio has a summable majorant
even near the outer face of the cylinder. To estimate a remote term,
place the screening shell at the modified central observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory QFTInfra.Foundation
open Filter Coupling Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Topology RealInnerProductSpace Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {K : Kernel P.menu.A} {L : Direction P i} {C : ℝ}
    {S : Finset Site} {j : Site} {m s : ℕ} {mesh : ℕ → ℝ} {V : Set (Point 2)}

theorem score_exterior (hm : m + 2 ≤ latticeRadius j)
    (z : Point 2) (hz : z ∈ (fun x => x + latticePoint 1 j) '' region P i) :
    (m:ℝ)+1 < ‖z‖ := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hb := Metric.mem_ball.mp hx
  rw [dist_zero_right] at hb
  have he := norm_sub_norm_le (latticePoint 1 j) (-x)
  rw [Annulus.physical_norm zero_lt_one,one_mul,norm_neg,sub_neg_eq_add,add_comm (latticePoint 1 j) x] at he
  have ht : (m:ℝ) + 2 ≤ latticeRadius j := by exact_mod_cast hm
  linarith only [ht,he,hb,P.radius_lt i]

theorem score_cells (hs : 0 < s) (hj : j ∈ Gauge.region s (box m)) :
    ‖latticePoint (s:ℝ)⁻¹ j‖ ≤ (m:ℝ)+1 := by
  obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp hj
  have ht := (Seam.cell_bounds he).1
  have hl := Nat.mul_le_mul_left s (mem_box_iff_latticeRadius_le.mp hz)
  have hu : latticeRadius j ≤ s*(m+1) := by rw [Nat.mul_succ]; omega
  rw [Annulus.physical_norm (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast hu

theorem letter_window (hk : Eligible P i μ K) (hr : Realized P μ K)
    (hs : box m ⊆ S) (hv : ∀ z ∈ V, (m:ℝ)+1 < ‖z‖)
    (x : Site → P.menu.A) (a : P.menu.A)
    (hc : 0 < C) {F : TemperedField → ℝ} (hF : Coupling.Reserve.Window V F)
    (hb : ∀ X, |F X| ≤ C) {u : Lp ℝ 2 μ.toMeasure} (hu : u =ᵐ[μ.toMeasure] F) :
    |mean μ K S x u - mean μ K S (Function.update x 0 a) u| ≤
      C * ((12/P.menu.floor) * Gauge.flux m) := by
  obtain ⟨s,W,_,_,he⟩ := hr
  obtain ⟨g,rfl⟩ := hF.bounded
  refine le_of_tendsto' (((mixed_mean hk.support he S x g hu).sub
    (mixed_mean hk.support he S (Function.update x 0 a) g hu)).abs) (fun n => ?_)
  have hpos := (W n).pos
  obtain ⟨T,hT,hg⟩ := hF.spin ν p (show 0 < (s n : ℝ)⁻¹ by positivity)
  exact Null.spin_letter (W n) x (Function.update x 0 a) (zero_box 0)
    (by rwa [Nat.zero_add]) (fun _ hn => (Function.update_of_ne hn _ _).symm)
    (by rw [Nat.zero_add]; exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
      (score_cells hpos he₂).not_gt (hv _ (hT e he₁))) hg hc.le (fun _ => hb _)

theorem letter_gap (hk : Eligible P i μ K) (hr : Realized P μ K)
    (hs : box m ⊆ S) (hv : ∀ z ∈ V, (m:ℝ)+1 < ‖z‖)
    (x : Site → P.menu.A) (a : P.menu.A)
    (hc : 0 < C) {u : Lp ℝ 2 μ.toMeasure}
    (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) (hb : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ C) :
    |mean μ K S x u - mean μ K S (Function.update x 0 a) u| ≤
      C * ((12/P.menu.floor) * Gauge.flux m) := by
  obtain ⟨v,ht,hw⟩ := clip_window hc.le hu hb
  rw [mean_eq hk.support S x hu,mean_eq hk.support S _ hu,← inner_sub_left]
  refine le_of_tendsto' ((tendsto_const_nhds.inner (𝕜 := ℝ) ht).abs) (fun n => ?_)
  obtain ⟨F,hF,hb',he⟩ := hw n
  have hl := window_local hF he
  rw [inner_sub_left,← mean_eq hk.support S x hl,← mean_eq hk.support S _ hl]
  exact letter_window hk hr hs hv x a hc hF hb' he

theorem ScoreBound.remote (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : Eligible P i μ K) (hr : Realized P μ K) (x : Site → P.menu.A) (a : P.menu.A)
    (hs : box m ⊆ S) (hj : j ∈ S) (hm : m+2 ≤ latticeRadius j) :
    |siteValue μ K L S x j - siteValue μ K L S (Function.update x 0 a) j| ≤
      C * ((12/P.menu.floor) * Gauge.flux m) := by
  obtain ⟨u,hu,he,hb⟩ := h.vector hc hk (x j)
  have hj' : j ≠ 0 := by
    rintro rfl
    have : latticeRadius 0 ≤ 0 := mem_box_iff_latticeRadius_le.mp (zero_box 0)
    omega
  have he' : u =ᵐ[μ.toMeasure] (signed L).scoreFn K (Function.update x 0 a j) := by
    rwa [Function.update_of_ne hj']
  rw [siteValue_mean hμ x hj he,siteValue_mean hμ _ hj he']
  refine letter_gap hk hr hs (score_exterior (P := P) (i := i) hm) x a hc
    (shiftLp_local hμ _ hu) ?_
  have ht := shift_preserving hμ (latticePoint 1 j)
  filter_upwards [Lp.coeFn_compMeasurePreserving u ht,ht.quasiMeasurePreserving.ae hb]
    with X hX hX'
  exact (congrArg abs hX).trans_le hX'

end UniqueCFT.Report.Lift
end
