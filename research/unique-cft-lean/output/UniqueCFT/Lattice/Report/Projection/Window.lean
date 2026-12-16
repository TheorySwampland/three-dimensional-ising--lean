module

public import UniqueCFT.Lattice.Report.Projection.Mean
public import UniqueCFT.Lattice.Report.ReverseTail
public import UniqueCFT.Lattice.Reserve.Window
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The real finite-cylinder bound passes directly from the spin
screening inequality to the continuum posterior. The common window
and block radius do not depend on the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open Coupling Coupling.Reserve Lift Mixing Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)}
    {V : Set (Point 2)} {K : Kernel P.menu.A} {R : ℝ} {k m : ℕ}
    {S T : Finset Site} {x y : Site → P.menu.A} {F : TemperedField → ℝ}

theorem cell_cover {d : ℕ} (hd : 0 < d) (hv : ∀ z ∈ V, ‖z‖ ≤ (k:ℝ)) (hF : Coupling.Reserve.Window V F)
    (ν : CriticalState) (p : NormalizationTest) :
    SpinLocal ((box (k+1)).biUnion (Seam.cell d))
      (F ∘ normalizedMagnetization ν p (d:ℝ)⁻¹) := by
  obtain ⟨t,ht,h⟩ := hF.spin ν p (show 0 < (d:ℝ)⁻¹ by positivity)
  refine h.mono fun i hi => Finset.mem_biUnion.mpr ⟨_,owner_box hd ?_,owner_mem hd i⟩
  apply mem_box_iff_latticeRadius_le.mpr
  have hb := hv _ (ht i hi)
  rw [Annulus.physical_norm (by positivity),inv_mul_le_iff₀ (by positivity)] at hb
  exact_mod_cast hb

theorem mixed_mean (hL : Local K R) (h : Mixed s W μ K) (S : Finset Site)
    (x : Site → P.menu.A) (F : TemperedField →ᵇ ℝ) {u : Lp ℝ 2 μ.toMeasure}
    (hu : u =ᵐ[μ.toMeasure] F) :
    Tendsto (fun j => weightedMean ν (Instrument.likelihood (W j).copies S x)
      (F ∘ normalizedMagnetization ν p (s j : ℝ)⁻¹)) atTop (𝓝 (mean μ K S x u)) := by
  have hm := h S x (1 : TemperedField →ᵇ ℝ)
  simp only [FunLike.coe_one,Pi.one_apply,one_mul] at hm
  have hh := (h S x F).div hm (mass_pos hL μ S x).ne'
  have he : (∫ X, u X * Lift.record K S x X ∂μ.toMeasure) =
      ∫ X, F X * Lift.record K S x X ∂μ.toMeasure :=
    integral_congr_ae (hu.mul (EventuallyEq.rfl (f := Lift.record K S x)))
  rw [mean,he]
  refine hh.congr fun j => ?_
  unfold weightedMean
  simp only [Pi.div_apply,Function.comp_apply,mul_comm]

theorem window_tail (hL : Local K R) (h : Realized P μ K)
    (hv : ∀ z ∈ V, ‖z‖ ≤ (k:ℝ)) (hF : Coupling.Reserve.Window V F) (hb : ∀ X, |F X| ≤ 1)
    {u : Lp ℝ 2 μ.toMeasure} (hu : u =ᵐ[μ.toMeasure] F)
    (hS : box m ⊆ S) (hT : box m ⊆ T) (hxy : ∀ i ∈ box m, x i = y i) :
    |mean μ K S x u - mean μ K T y u| ≤ Reach.budget (k+1) (box m) (box m) := by
  obtain ⟨s,W,_,_,he⟩ := h
  obtain ⟨g,rfl⟩ := hF.bounded
  refine le_of_tendsto (((mixed_mean hL he S x g hu).sub (mixed_mean hL he T y g hu)).abs)
    (.of_forall fun j => ?_)
  exact (W j).spin_tail hS hT hxy (cell_cover (W j).pos hv hF ν p) (fun _ => hb _)

end UniqueCFT.Report.Projection

namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open Coupling Coupling.Reserve
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)} {B ε : ℝ}

private def clip (B x : ℝ) : ℝ := max (-B) (min B x)

private theorem clip_le (hb : 0 ≤ B) (x : ℝ) : |clip B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hb) (min_le_left _ _)⟩

private theorem clip_difference (x y : ℝ) (hy : |y| ≤ B) :
    |clip B x - y| ≤ |x - y| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rw [clip,abs_le]
  constructor
  · apply le_sub_iff_add_le.mpr
    apply le_max_of_le_right
    exact le_min ((add_le_of_nonpos_left (neg_nonpos.mpr (abs_nonneg _))).trans h₂)
      (le_sub_iff_add_le.mp (neg_abs_le (x-y)))
  · apply sub_le_iff_le_add.mpr
    exact max_le (h₁.trans (le_add_of_nonneg_left (abs_nonneg _)))
      ((min_le_right _ _).trans (sub_le_iff_le_add.mp (le_abs_self _)))

theorem clip_window (hb : 0 ≤ B) {u : Lp ℝ 2 μ.toMeasure}
    (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)
    (hB : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) :
    ∃ v : ℕ → Lp ℝ 2 μ.toMeasure, Tendsto v atTop (𝓝 u) ∧
      ∀ n, ∃ F : TemperedField → ℝ, Coupling.Reserve.Window V F ∧ (∀ X, |F X| ≤ B) ∧
        v n =ᵐ[μ.toMeasure] F := by
  have hc : u ∈ closure (Cylinder.functions V μ.toMeasure : Set (Lp ℝ 2 μ.toMeasure)) :=
    Cylinder.total V μ.toMeasure hu
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hc
  have hf (n) : ∃ F : TemperedField → ℝ, Coupling.Reserve.Window V F ∧ (∀ X, |F X| ≤ B) ∧
      ∃ v : Lp ℝ 2 μ.toMeasure, v =ᵐ[μ.toMeasure] F ∧ dist v u ≤ dist (w n) u := by
    obtain ⟨ι,hi,f,G,_,hG,_,he⟩ := hw n
    let F (X : TemperedField) : ℝ := clip B (G (Cylinder.read f X))
    have hg : Continuous (fun y => clip B (G y)) :=
      continuous_const.max (continuous_const.min hG)
    have ha : Coupling.Reserve.Window V F := ⟨ι,hi,f,fun y => clip B (G y),B,hg,fun _ => clip_le hb _,rfl⟩
    have hm : MemLp F 2 μ.toMeasure :=
      MemLp.of_bound (hg.measurable.comp (Cylinder.read_measurable f)).aestronglyMeasurable B
        (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (clip_le hb _))
    refine ⟨F,ha,fun _ => clip_le hb _,hm.toLp F,hm.coeFn_toLp,?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (hm.toLp F) u,Lp.coeFn_sub (w n) u,
      hm.coeFn_toLp,he,hB] with X h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,Real.norm_eq_abs,Real.norm_eq_abs]
    exact clip_difference _ _ h₅
  choose F hF hfb hv₀ using hf
  choose v he hv using hv₀
  exact ⟨v,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hv
    (tendsto_iff_dist_tendsto_zero.mp ht)),fun n => ⟨F n,hF n,hfb n,he n⟩⟩

end UniqueCFT.Report.Projection
end
