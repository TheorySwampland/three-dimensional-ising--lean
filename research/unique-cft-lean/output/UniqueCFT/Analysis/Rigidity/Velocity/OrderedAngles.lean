module

public import UniqueCFT.Analysis.Rigidity.Velocity.RatioChart
public import UniqueCFT.Analysis.Rigidity.Velocity.Angles
public import UniqueCFT.Analysis.Rigidity.Velocity.Fixed

/-! Angular control and ordered slopes on *all* pairs of a fixed
finite sample. The constants do not depend on the relative scales
of chords and need no lower bound on their lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter Metric
open scoped Topology RealInnerProductSpace Classical

abbrev RatioProfile (E ι : Type*) := (ι × ι → E) × (ChordPair ι → ℝ)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {F : E → ℝ} {ε η C : ℝ}

def ratioProfile (p : ι → E) : RatioProfile E ι := (directions p,ratios p)

theorem ratioProfile_mem (p : ι → E) : ratioProfile p ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  refine max_le (mem_closedBall_zero_iff.mp (directions_mem p))
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun a => ?_))
  have h := scaleRatio_mem (norm_nonneg (chord p a.1)) (norm_nonneg (chord p a.2))
  change ‖scaleRatio ‖chord p a.1‖ ‖chord p a.2‖‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

variable [FiniteDimensional ℝ E]

open RatioChart in
theorem local_ordered_angles (hs : Simultaneous (RatioChart E ι))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (hη : 0 < η) (q : RatioProfile E ι) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:ι → E),q), ratioProfile z.1 = z.2 →
      ∃ V : ι → E, Linked F C ε z.1 V ∧ OrderedRates ε η z.1 V := by
  let Z := (ι → E) × RatioProfile E ι
  let center : Z := (0,q)
  let lift : Z → RatioChart E ι × (ι × ι → E) :=
    fun z => ((z.1,z.2.2 - q.2),z.2.1)
  have hc : Continuous lift :=
    (continuous_fst.prodMk (continuous_snd.snd.sub continuous_const)).prodMk continuous_snd.fst
  have ht : Tendsto lift (𝓝 center) (𝓝 (0,q.1)) :=
    hc.tendsto' _ _ (by simp [lift,center])
  obtain ⟨C,hC,h⟩ := local_angles hs (position (E := E) (ι := ι)) hF hz hn hε (tests E q.2) (analytic (E := E) q.2) q.1
  have hk : ∀ᶠ z in 𝓝 center, ∀ a, safeRatio C ε η (q.2 a) (z.2.2 a) :=
    eventually_all.mpr fun a =>
      (show Tendsto (fun z : Z => z.2.2 a) (𝓝 center) (𝓝 (q.2 a)) from
        ((continuous_apply a).comp continuous_snd.snd).tendsto _).eventually
          (near_ratio hε hη _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually h,hk] with z hv hz hr
  obtain ⟨V,hV,hf⟩ := hv (congrArg Prod.fst hr)
  exact ⟨V.1,hV,ordered (lift z).1 V q.2 z.2.2 hε hz (congrArg Prod.snd hr) rfl hf⟩

theorem profiled_angles (hs : Simultaneous (RatioChart E ι))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ᶠ p in 𝓝 (0:ι → E), ∃ V : ι → E,
      Linked F C ε p V ∧ OrderedRates ε η p V := by
  let := FiniteDimensional.proper ℝ (RatioProfile E ι)
  let P := fun C (p : ι → E) q => ratioProfile p = q →
    ∃ V : ι → E, Linked F C ε p V ∧ OrderedRates ε η p V
  have hm : ∀ C D p q, C ≤ D → P C p q → P D p q := by
    intro C D p q h hq he
    obtain ⟨V,hV,h₁⟩ := hq he
    exact ⟨V,hV.mono h,h₁⟩
  obtain ⟨C,hC,h⟩ := compact_parameter (a := (0:ι → E))
    (isCompact_closedBall (0:RatioProfile E ι) 1) P hm (fun q _ => local_ordered_angles hs hF hz hn hε hη q)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp
  obtain ⟨V,hV,h₁⟩ := hp _ (ratioProfile_mem p) rfl
  exact ⟨V,hV,h₁⟩

theorem ordered_ball (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      ∃ V : ι → E, Linked F C ε p V ∧ OrderedRates ε η p V := by
  have hs := simultaneous (sign_select (RatioChart E ι × ℝ))
  obtain ⟨C,hC,h⟩ := profiled_angles hs hF hz hn hε hη
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  exact ⟨C,hC,r,hr,fun p hp => ht (mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i => mem_closedBall_zero_iff.mp (hp i)))⟩

theorem ordered_angles (hs : Simultaneous (RatioChart E ι))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ᶠ p in 𝓝 (0:ι → E), ∃ (V : ι → E) (L : ι → ι → ℝ),
      (∀ i, V i ∈ body F C (p i)) ∧
      (∀ i j, link C (p i) (p j) (V i) (V j) ∧ L i j ∈ Icc (1:ℝ) C ∧
        ‖(V j-V i)-L i j • (p j-p i)‖ ≤ ε*‖p j-p i‖) ∧
      ∀ i j k l, comparable ε η ‖p j-p i‖ ‖p l-p k‖ (L i j) (L k l) := by
  obtain ⟨C,hC,h⟩ := profiled_angles hs hF hz hn hε hη
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp
  obtain ⟨V,hV,h₁⟩ := hp
  exact ⟨V,fun i j => rate (chord p (i,j)) (chord V (i,j)),hV.vertex,
    fun i j => ⟨hV.pair i j,hV.bounds (i,j),hV.error (i,j)⟩,
    fun i j k l => h₁ (i,j) (k,l)⟩

end UniqueCFT.Rigidity.Velocity
end
