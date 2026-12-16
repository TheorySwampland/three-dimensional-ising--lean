module

public import UniqueCFT.Lattice.Report.Projection.Bound
public import UniqueCFT.Lattice.Report.Projection.Window
public import UniqueCFT.Lattice.Report.Projection.Bracket
import Mathlib.Tactic.Linarith

/-! The cylinder screening estimate controls the norm of the
difference of local densities. This gives exponential continuity
uniformly on the unit ball of each bounded local field L² space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open Coupling Lift
open scoped Classical Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {V : Set (Point 2)} {K : Kernel P.menu.A} {R B : ℝ} {k m : ℕ}
    {S T : Finset Site} {x y : Site → P.menu.A} {F : TemperedField → ℝ}

theorem window_local (hF : Coupling.Reserve.Window V F)
    {u : Lp ℝ 2 μ.toMeasure} (hu : u =ᵐ[μ.toMeasure] F) :
    u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure := by
  obtain ⟨ι,hi,f,G,_,hg,_,rfl⟩ := hF
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((hg.measurable.comp (Cylinder.read_local f)).aestronglyMeasurable.congr hu.symm)

theorem window_scale (hF : Coupling.Reserve.Window V F) (c : ℝ) :
    Coupling.Reserve.Window V (fun X => c * F X) := by
  obtain ⟨ι,hi,f,G,C,hg,hb,rfl⟩ := hF
  refine ⟨ι,hi,f,fun z => c * G z,|c| * C,continuous_const.mul hg,fun z => ?_,rfl⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

theorem bounded_tail (hL : Local K R) (h : Realized P μ K)
    (hv : ∀ z ∈ V, ‖z‖ ≤ (k:ℝ)) (hb : 0 < B)
    {u : Lp ℝ 2 μ.toMeasure} (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)
    (hB : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B)
    (hS : box m ⊆ S) (hT : box m ⊆ T) (hxy : ∀ i ∈ box m, x i = y i) :
    |⟪density hL μ V S x - density hL μ V T y,u⟫| ≤
      B * Reach.budget (k+1) (box m) (box m) := by
  obtain ⟨v,ht,hv'⟩ := clip_window hb.le hu hB
  refine le_of_tendsto ((tendsto_const_nhds.inner (𝕜 := ℝ) ht).abs)
    (.of_forall fun j => ?_)
  obtain ⟨F,hF,hb',he⟩ := hv' j
  have hc (X) : |B⁻¹ * F X| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
    exact hb' X
  have he' : ⇑(B⁻¹ • v j) =ᵐ[μ.toMeasure] fun X => B⁻¹ * F X := by
    filter_upwards [Lp.coeFn_smul B⁻¹ (v j),he] with X h₁ h₂
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂]
  have ha := window_scale hF B⁻¹
  have hh := window_tail hL h hv ha hc he' hS hT hxy
  have hl := window_local ha he'
  rw [mean_eq hL S x hl,mean_eq hL T y hl,← inner_sub_left,
    real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb] at hh
  exact hh

theorem density_diff (hL : Local K R) (h : Realized P μ K)
    (hv : ∀ z ∈ V, ‖z‖ ≤ (k:ℝ)) (hb : 0 < B)
    (hB : ∀ S x, ∀ᵐ X ∂μ.toMeasure, |localWeight μ K V S x X| ≤ B)
    (hS : box m ⊆ S) (hT : box m ⊆ T) (hxy : ∀ i ∈ box m, x i = y i) :
    ‖density hL μ V S x - density hL μ V T y‖^2 ≤
      (B+B) * Reach.budget (k+1) (box m) (box m) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (le_abs_self _).trans (bounded_tail hL h hv (add_pos hb hb)
    ((lpMeas ℝ ℝ (localField V) 2 μ.toMeasure).sub_mem (density_local hL μ V S x)
      (density_local hL μ V T y)) ?_ hS hT hxy)
  filter_upwards [Lp.coeFn_sub (density hL μ V S x) (density hL μ V T y),
    density_ae hL μ V S x,density_ae hL μ V T y,hB S x,hB T y] with X h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.sub_apply,h₂,h₃]
  exact (abs_sub _ _).trans (add_le_add h₄ h₅)

def ratio : ℝ := 7/8

theorem ratio_pos : 0 < ratio := by norm_num [ratio]

theorem ratio_lt : ratio < 1 := by norm_num [ratio]

theorem budget_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Reach.budget k (box n) (box n) ≤ C * (ratio^(n+1))^2 := by
  let g (n : ℕ) := Reach.budget k (box n) (box n) / (ratio^(n+1))^2
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [ratio] : 0 ≤ (3/4) / ratio^2) (by norm_num [ratio])
  have hh := hs.const_mul (216 * (2:ℝ)^(k+6) / ratio^2)
  rw [mul_zero] at hh
  have ht : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => div_nonneg (Reach.budget_nonneg _ _ _) (sq_nonneg _))
      ?_ hh
    filter_upwards [Reach.eventually_geometric k] with n hn
    refine (div_le_div_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_
    rw [pow_succ ratio n,mul_pow,div_pow (3/4 : ℝ) (ratio^2) n,← pow_mul ratio n 2,mul_comm n 2,pow_mul ratio 2 n]
    ring
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  refine ⟨max 0 C,le_max_left _ _,fun n => ?_⟩
  have hr := ratio_pos
  exact (div_le_iff₀ (by positivity : 0 < (ratio^(n+1))^2)).mp
    ((hC ⟨n,rfl⟩).trans (le_max_right _ _))

/-- The same estimate holds simultaneously for every finite conditioning
set, observed table and local square-integrable reading. -/
structure Uniform {A : Type} [Fintype A] (μ : FieldLaw) (K : Kernel A)
    (V : Set (Point 2)) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure,
    ∀ S x, |mean μ K S x u| ≤ B * ‖u‖
  tail : ∀ u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure, ∀ m S T x y,
    box m ⊆ S → box m ⊆ T → (∀ i ∈ box m, x i = y i) →
    |mean μ K S x u - mean μ K T y u| ≤ B * ‖u‖ * ratio^(m+1)

theorem uniform (hL : Local K R) (h : Realized P μ K)
    {c : ℝ} (hF : Floor K c) (hc : 0 < c) (hV : Bornology.IsBounded V) :
    ∃ B, Uniform μ K V B := by
  obtain ⟨a,ha⟩ := isBounded_iff_forall_norm_le.mp hV
  obtain ⟨k,hk⟩ := exists_nat_gt a
  have hv : ∀ z ∈ V, ‖z‖ ≤ (k:ℝ) := fun z hz => (ha z hz).trans hk.le
  obtain ⟨C,hC,hb⟩ := budget_bound (k+1)
  obtain ⟨s,W,hs,hμ,hW⟩ := h
  obtain ⟨B,hB,he⟩ := localWeight_uniform hμ hV hL hF hc
  let D := Real.sqrt ((B+B)*C)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨max B D,le_max_of_le_left hB.le,?_,?_⟩
  · intro u hu S x
    rw [mean_eq hL S x hu]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((density_norm hL hB.le (he S x)).trans (le_max_left _ _)) (norm_nonneg _))
  intro u hu m S T x y hS hT hxy
  have hs' := density_diff hL (show Realized P μ K from ⟨s,W,hs,hμ,hW⟩) hv hB he hS hT hxy
  have hd' : ‖density hL μ V S x - density hL μ V T y‖ ≤ D * ratio^(m+1) := by
    have hr := ratio_pos
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,show D^2 = (B+B)*C from Real.sq_sqrt (by positivity),mul_assoc]
    exact hs'.trans (mul_le_mul_of_nonneg_left (hb m) (by positivity))
  rw [mean_eq hL S x hu,mean_eq hL T y hu,← inner_sub_left,mul_right_comm (max B D)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hd'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ratio_pos.le _)))
    (norm_nonneg _))

end UniqueCFT.Report.Projection
end
