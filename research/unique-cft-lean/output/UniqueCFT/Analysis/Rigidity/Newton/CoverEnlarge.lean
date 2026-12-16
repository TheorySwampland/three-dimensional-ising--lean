module

public import UniqueCFT.Analysis.Rigidity.Newton.Cover
import Mathlib.Tactic.Linarith

/-! Nonvanishing on the added angular collars allows the old set
of tracks to be retained throughout the larger interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U l w : ℝ} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

omit [NormedSpace ℝ E] in
theorem collar_lower (hl : L < l) (hLU : L < U)
    (hf : ∀ u ∈ Icc L U, ContinuousAt f ((a,0),u))
    (hout : ∀ u ∈ Icc L U, u ∉ Ioo l w → f ((a,0),u) ≠ 0) :
    ∃ d > (0:ℝ), ∀ᶠ q in 𝓝 (a,(0:ℝ)), ∀ u ∈ Icc L U \ Ioo l w, d ≤ |f (q,u)| := by
  have hc : ContinuousOn (fun u => |f ((a,0),u)|) (Icc L U \ Ioo l w) := by
    intro u hu
    exact ((hf u hu.1).comp (continuousAt_const.prodMk_nhds continuousAt_id)).abs.continuousWithinAt
  have hs := (isCompact_Icc (a := L) (b := U)).diff (isOpen_Ioo (a := l) (b := w))
  obtain ⟨u,hu,hm⟩ := hs.exists_isMinOn ⟨L,⟨le_rfl,hLU.le⟩,fun h => hl.asymm h.1⟩ hc
  have hp := abs_pos.mpr (hout u hu.1 hu.2)
  refine ⟨_,half_pos hp,hs.eventually_forall_of_forall_eventually ?_⟩
  intro v hv
  have hv' : |f ((a,0),u)| / 2 < |f ((a,0),v)| :=
    (half_lt_self hp).trans_le (hm hv)
  exact ((hf v hv.1).abs.eventually (lt_mem_nhds hv')).mono fun _ h => h.le

theorem Pattern.enlarge_eq (p : Pattern f a l w m) (hl : L < l) (hw : w < U) (hne : l < w)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u))
    (hout : ∀ u ∈ Icc L U, u ∉ Ioo l w → f ((a,0),u) ≠ 0) :
    ∃ q : Pattern f a L U m, q.B = p.B := by
  have hLU := hl.trans (hne.trans hw)
  obtain ⟨M,hM,hf'⟩ := angle_bound hLU (fun u hu => (hf u hu).continuousAt)
  obtain ⟨d,hd,hg⟩ := collar_lower hl hLU (fun u hu => (hf u hu).continuousAt) hout
  obtain ⟨η,hη,ε,hε,he⟩ := p.margin
  obtain ⟨γ,hγ,hv⟩ := small_rectangle (a := a) (P := fun q =>
    (∀ u ∈ Icc L U, |f (q,u)| ≤ M) ∧ ∀ u ∈ Icc L U \ Ioo l w, d ≤ |f (q,u)|)
    ((hf'.and hg).mono fun _ h _ => h)
  have hh := ((p.growth hM hf').and (gt_mem_nhds hε)).and (gt_mem_nhds hγ)
  obtain ⟨δ,⟨⟨hp,hε'⟩,hγ'⟩,hδ⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  let D := max M ((U-L)^m)
  obtain ⟨C,⟨h,hC⟩,hc⟩ := ((hp.and (eventually_ge_atTop 1)).and
    (eventually_ge_atTop (D/d))).exists
  have hi : ∀ b ∈ p.B, b (a,0) ∈ Ioo L U :=
    fun b hb => Ioo_subset_Ioo hl.le hw.le (p.inside b hb)
  refine ⟨⟨p.B,p.branch,hi,C,hC,δ,hδ,?_⟩,rfl⟩
  intro y hy r hr u hu
  by_cases ht : u ∈ Ioo l w
  · exact h y hy r hr u (Ioo_subset_Icc_self ht)
  have hu' := (hv y (ball_subset_ball hγ'.le hy) r ⟨hr.1,hr.2.trans hγ'.le⟩).2 u ⟨hu,ht⟩
  have hD : D ≤ C*|f ((y,r),u)| :=
    ((div_le_iff₀ hd).mp hc).trans (mul_le_mul_of_nonneg_left hu' (zero_le_one.trans hC))
  obtain ⟨b,hb,_⟩ := (h y hy r hr l (left_mem_Icc.mpr hne.le)).1
  refine ⟨⟨b,hb,?_⟩,?_⟩
  · have hm := he y (ball_subset_ball hε'.le hy) r ⟨hr.1,hr.2.trans hε'.le⟩ b hb
    have hd' : |u-b (y,r)| ≤ U-L := abs_le.mpr ⟨by linarith only [hm.2,hw,hη,hu.1],
      by linarith only [hm.1,hl,hη,hu.2]⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) hd' m).trans ((le_max_right _ _).trans hD)
  intro z hz s hs v hv' K hk _
  have hv'' := (hv z (ball_subset_ball hγ'.le hz) s
    ⟨hs.1,hs.2.trans (hr.2.trans hγ'.le)⟩).1 v hv'
  exact hv''.trans ((le_max_left _ _).trans (hD.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hC)
      (one_le_pow₀ hk)) (abs_nonneg _))))

theorem Pattern.enlarge (p : Pattern f a l w m) (hl : L < l) (hw : w < U) (hne : l < w)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u))
    (hout : ∀ u ∈ Icc L U, u ∉ Ioo l w → f ((a,0),u) ≠ 0) :
    Nonempty (Pattern f a L U m) :=
  ⟨(p.enlarge_eq hl hw hne hf hout).choose⟩

end UniqueCFT.Rigidity.Newton
end
