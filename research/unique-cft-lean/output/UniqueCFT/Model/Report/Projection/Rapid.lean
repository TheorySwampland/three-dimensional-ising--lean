module

public import UniqueCFT.Conformal.Radial.BoundedSeries
public import UniqueCFT.Lattice.Report.Null.BoundedPosterior
public import UniqueCFT.Lattice.Report.Null.Localized
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Prediction of a rapidly localized magnetic series from the
entire alphabet. Each component has a polynomial loss in its support
radius in every seminorm. The sum therefore defines a linear map to
the rapidly localized report readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Report (Protocol)
open UniqueCFT.Report
open UniqueCFT.Report.Lift (Kernel Local Realized)
open UniqueCFT.Report.Projection
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {K : Kernel P.menu.A} {R : ℝ}
    (hL : Local K R) (h : Realized P μ K)

theorem inside_extent (j : ℕ) (z : Point 2) (hz : z ∈ inside (packetRadius j)) :
    ‖z‖ ≤ (Null.extent j:ℝ) := by
  refine (norm_le_euclidean_radius z).trans ((show _ < packetRadius j from hz).le.trans_eq ?_)
  simp [packetRadius,Null.extent]

include hL h

theorem predict_limit (F : boundedSeries μ) (j : ℕ) (x : Site → P.menu.A) :
    Tendsto (fun m => mean μ K (box m) x (F.val j)) atTop
      (𝓝 (posterior μ K (F.val j) x)) := by
  obtain ⟨hl,_,hb,_⟩ := F.property
  exact bounded_limit hL h (inside_extent j) (hl j) (hb j) x

theorem predict_absolute (F : boundedSeries μ) (x : Site → P.menu.A) :
    Summable (fun j => posterior μ K (F.val j) x) := by
  obtain ⟨hl,b,hb,hs⟩ := F.property
  have h₀ : Summable b := by simpa using hs 0
  exact h₀.of_norm_bounded fun j => (Real.norm_eq_abs _).trans_le
    (posterior_bound hL h (inside_extent j) (hl j) (hb j) x)

theorem predict_localized (F : boundedSeries μ) :
    (fun x => ∑' j, posterior μ K (F.val j) x) ∈ Null.localized P.menu.A := by
  obtain ⟨hl,b,hb,hs⟩ := F.property
  have h₀ : Summable b := by simpa using hs 0
  have hn (j : ℕ) : 0 ≤ b j := (hb j).exists.elim fun _ hx => (abs_nonneg _).trans hx
  refine Null.localized_iff.mpr fun q => ?_
  obtain ⟨C,hC,hp⟩ := Null.budget_polynomial q
  let M := ∑' j : ℕ, C * ((1+(j:ℝ))^q * b j)
  refine ⟨max (∑' j, b j) M,le_max_of_le_left (tsum_nonneg hn),fun x => ?_,?_⟩
  · rw [← Real.norm_eq_abs]
    refine le_trans ?_ (le_max_left _ _)
    exact (predict_absolute hL h F x).hasSum.norm_le_of_bounded h₀.hasSum fun j =>
      (Real.norm_eq_abs _).trans_le (posterior_bound hL h (inside_extent j) (hl j) (hb j) x)
  intro m x y hxy
  rw [← Real.norm_eq_abs,← Real.norm_of_nonneg (by positivity : 0 ≤ (1+(m:ℝ))^q),← norm_mul]
  refine le_trans ?_ (le_max_right _ _)
  have he := ((predict_absolute hL h F x).hasSum.sub
    (predict_absolute hL h F y).hasSum).mul_left ((1+(m:ℝ))^q)
  refine he.norm_le_of_bounded ((hs q).mul_left C).hasSum fun j => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+(m:ℝ))^q)]
  refine (mul_le_mul_of_nonneg_left
    (posterior_screen hL h (inside_extent j) (hl j) (hb j) hxy) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hp j m) (hn j)).trans_eq (by ring)

theorem predict_add (F G : boundedSeries μ) (j : ℕ) (x : Site → P.menu.A) :
    posterior μ K ((F+G).val j) x =
      posterior μ K (F.val j) x + posterior μ K (G.val j) x := by
  refine tendsto_nhds_unique (predict_limit hL h (F+G) j x)
    (((predict_limit hL h F j x).add (predict_limit hL h G j x)).congr fun m => ?_)
  rw [mean_eq hL _ _ (F.property.1 j),mean_eq hL _ _ (G.property.1 j),
    mean_eq hL _ _ ((F+G).property.1 j)]
  exact (inner_add_right _ _ _).symm

theorem predict_smul (c : ℝ) (F : boundedSeries μ) (j : ℕ) (x : Site → P.menu.A) :
    posterior μ K ((c • F).val j) x = c * posterior μ K (F.val j) x := by
  refine tendsto_nhds_unique (predict_limit hL h (c • F) j x)
    (((predict_limit hL h F j x).const_mul c).congr fun m => ?_)
  rw [mean_eq hL _ _ (F.property.1 j),mean_eq hL _ _ ((c • F).property.1 j)]
  exact (real_inner_smul_right _ _ _).symm

def predict : boundedSeries μ →ₗ[ℝ] Null.localized P.menu.A where
  toFun F := ⟨fun x => ∑' j, posterior μ K (F.val j) x,predict_localized hL h F⟩
  map_add' F G := by
    refine Subtype.ext (funext fun x => ?_)
    change ∑' j, posterior μ K ((F+G).val j) x = _ + _
    simp_rw [predict_add hL h F G]
    exact (predict_absolute hL h F x).tsum_add (predict_absolute hL h G x)
  map_smul' c F := by
    refine Subtype.ext (funext fun x => ?_)
    change ∑' j, posterior μ K ((c • F).val j) x = c * ∑' j, posterior μ K (F.val j) x
    simp_rw [predict_smul hL h c F,tsum_mul_left]

theorem predict_apply (F : boundedSeries μ) (x : Site → P.menu.A) :
    (predict hL h F).val x = ∑' j, posterior μ K (F.val j) x := rfl

end UniqueCFT.Radial
end
