module

public import UniqueCFT.Lattice.Report.Projection.Single
public import UniqueCFT.Lattice.Report.Insertion.Bound
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Whenever the only private dependence left in an insertion is a
single letter in its allowed cell, the observed insertion agrees with
the insertion of its field average. This applies also when no private
letter remains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {A : Type} {r s B C : ℝ} {f g : (Site → A) → ℝ}

theorem Decay.weaken (hf : Decay r B f) (hrs : r ≤ s) (hs : s < 1) :
    Decay s B f :=
  ⟨hf.pos.trans_le hrs,hs,hf.nonneg,hf.bound,fun m x y hxy =>
    (hf.vary m x y hxy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hf.pos.le hrs _) hf.nonneg)⟩

theorem bracket_sub [Fintype A] {w : Radial.Weight} (a : A)
    (hf : Decay r B f) (hg : Decay s C g)
    (hr : w.value^2*r < 1) (hs : w.value^2*s < 1) :
    bracket w a (f-g) = bracket w a f - bracket w a g := by
  have hw : w.value^2 * max r s < 1 := by
    rcases le_total r s with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have hh := max_lt hf.lt hg.lt
  have hf' := hf.weaken (le_max_left _ _) hh
  have hg' := hg.weaken (le_max_right _ _) hh
  rw [sub_eq_add_neg,← neg_one_smul ℝ g,hf'.bracket_add (hg'.smul _) hw,
    hg'.bracket_smul hw,neg_one_smul,sub_eq_add_neg]

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (w : Radial.Weight) (a : P.menu.A)
    {U : Set (Point 2)} {G : Probe P.menu.A} {z : Site}
    {F : (Site → P.menu.A) → ℝ} {v : Lp ℝ 2 μ.toMeasure}

include h in
theorem shifted_response_limit (L : Signed P i) (z : Site) (x : Site → P.menu.A) :
    Tendsto (fun m => insertAt μ K z (box m) x L / mass μ K (box m) x)
      atTop (𝓝 (response h L (shift z x))) := by
  obtain ⟨C,_,hc⟩ := response_shift_gap h L z
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (error_limit C)
  filter_upwards [eventually_subset_box {z}] with m hm
  rw [Real.dist_eq]
  exact hc m _ (Finset.Subset.refl _) (hm (Finset.mem_singleton_self _)) x

include h in
theorem single_difference (hf : BoxBound w B F) (hr : Represents μ K a F G)
    (hs : Supported (Metric.ball (latticePoint 1 z) (P.menu.radius i)) {z} G)
    (hU : Bornology.IsBounded U) (hv : v ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure)
    (he : v =ᵐ[μ.toMeasure] base K a {z} G) :
    ∃ L : Signed P i, F - posterior μ K v = response h L ∘ shift z := by
  obtain ⟨T,hT⟩ := hr
  obtain ⟨L,hL⟩ := single_signed h a hs
  obtain ⟨_,hw⟩ := physical_uniform h U hU
  obtain ⟨_,_,_,hl⟩ := h.support
  refine ⟨L,?_⟩
  funext x
  refine tendsto_nhds_unique ((h.pair_ratio a hf x).sub (hw.limit hv x))
    ((shifted_response_limit h L z x).congr' ?_)
  filter_upwards [eventually_subset_box T,eventually_subset_box {z}] with m hm hz
  have hz' : z ∈ box m := hz (Finset.mem_singleton_self z)
  rw [mean,hT (box m) hm x,← sub_div,insertAt,
    ← integral_sub (hs.product hl μ _ x)
      (show Integrable (fun X => v X * Lift.record K (box m) x X) μ.toMeasure from
        (bounded_record hl μ _ _).mul_integrable ((Lp.memLp v).integrable (by norm_num)))]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with X hX
  rw [hL,hX,← sub_mul,mul_assoc]
  exact congrArg (fun t : ℝ => (G x X - base K a {z} G X) * t) (Finset.mul_prod_erase _
    (fun j => (K (Coupling.shift (latticePoint 1 j) X)).mass (x j)) hz')

set_option synthInstance.maxHeartbeats 100000 in
theorem single_value (hw : w.value^2*ratio < 1) (hf : Decay r B F)
    (ht : w.value^2*r < 1) (hr : Represents μ K a F G)
    (hs : Supported (Metric.ball (latticePoint 1 z) (P.menu.radius i)) {z} G)
    (hU : Bornology.IsBounded U) (hv : v ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure)
    (he : v =ᵐ[μ.toMeasure] base K a {z} G) :
    observe h w a (bracket w a F) = value h w a v := by
  obtain ⟨L,hL⟩ := single_difference h w a (hf.boxBound ht) hr hs hU hv he
  obtain ⟨_,hu⟩ := physical_uniform h U hU
  rw [value,← sub_eq_zero,← map_sub,← bracket_sub a hf (hu.decay hv) ht hw,hL,
    bracket_shift,erase_response h w a hw]

theorem empty_value (hf : BoxBound w B F) (hr : Represents μ K a F G)
    (hs : ∀ X, Reads ∅ (fun x => G x X))
    (hU : Bornology.IsBounded U) (hv : v ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure)
    (he : v =ᵐ[μ.toMeasure] base K a ∅ G) :
    observe h w a (bracket w a F) = value h w a v := by
  obtain ⟨T,hT⟩ := hr
  obtain ⟨_,hu⟩ := physical_uniform h U hU
  have hm : F = posterior μ K v := by
    funext x
    refine tendsto_nhds_unique (h.pair_ratio a hf x) ((hu.limit hv x).congr' ?_)
    filter_upwards [eventually_subset_box T] with m hm
    rw [mean,hT (box m) hm x]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with X hX
    rw [hX,base,reading_mean]
    have he' : (fun y => G (Update.fill ∅ a y) X) = fun _ => G x X :=
      funext fun _ => hs X _ x (by simp)
    rw [he',Law.mean_const]
  rw [hm,value]

end UniqueCFT.Report.Projection
end
