module

public import UniqueCFT.Analysis.Rigidity.Newton.CoverEnlarge
import Mathlib.Tactic.Linarith

/-! A sector on which the central family has no zeros uses just
one constant track, with degree zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U u : ℝ} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

theorem nonzero_pattern (hLU : L < U) (hf : ∀ v ∈ Icc L U, AnalyticAt ℝ f ((a,0),v))
    (hne : ∀ v ∈ Icc L U, f ((a,0),v) ≠ 0) : Nonempty (Pattern f a L U 0) := by
  obtain ⟨M,_,hh⟩ := angle_bound hLU (fun v hv => (hf v hv).continuousAt)
  obtain ⟨d,hd,hg⟩ := collar_lower (w := U) hLU hLU (fun v hv => (hf v hv).continuousAt)
    (fun v hv _ => hne v hv)
  obtain ⟨δ,hδ,hv⟩ := small_rectangle (a := a) (P := fun q =>
    (∀ v ∈ Icc L U, |f (q,v)| ≤ M) ∧ ∀ v ∈ Icc L U \ Ioo U U, d ≤ |f (q,v)|)
    ((hh.and hg).mono fun _ h _ => h)
  let B : Track E := fun _ => (L+U)/2
  let C := max 1 (max 1 M/d)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨⟨{B},?_,?_,C,hC,δ,hδ,?_⟩⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.mp hb
    exact ⟨1,one_pos,analyticAt_const⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.mp hb
    exact ⟨by dsimp [B]; linarith only [hLU],by dsimp [B]; linarith only [hLU]⟩
  intro y hy r hr v h
  have hu := (hv y hy r hr).2 v ⟨h,fun h' => h'.1.asymm h'.2⟩
  have hD : max 1 M ≤ C*|f ((y,r),v)| :=
    ((div_le_iff₀ hd).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hC))
  refine ⟨⟨B,Finset.mem_singleton_self _,by rw [pow_zero]; exact (le_max_left _ _).trans hD⟩,?_⟩
  intro z hz s hs w hw K _ _
  rw [pow_zero,mul_one]
  exact ((hv z hz s ⟨hs.1,hs.2.trans hr.2⟩).1 w hw).trans ((le_max_right _ _).trans hD)

theorem angular_neighborhood {P : ℝ → Prop} (hLU : L < U) (hu : u ∈ Icc L U)
    (h : ∀ᶠ v in 𝓝 u, P v) :
    ∃ l w, l ∈ Icc L U ∧ w ∈ Icc L U ∧ l < w ∧ Icc l w ∈ 𝓝[Icc L U] u ∧
      ∀ v ∈ Icc l w, P v := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp h
  let l := max L (u-δ/2)
  let w := min U (u+δ/2)
  have hl : l ≤ u := max_le hu.1 (sub_le_self _ (half_pos hδ).le)
  have hw : u ≤ w := le_min hu.2 (le_add_of_nonneg_right (half_pos hδ).le)
  have hm : l < w := max_lt (lt_min hLU (by linarith only [hu.1,hδ]))
    (lt_min (by linarith only [hu.2,hδ]) (by linarith only [hδ]))
  refine ⟨l,w,⟨le_max_left _ _,hl.trans hu.2⟩,⟨hu.1.trans hw,min_le_left _ _⟩,hm,?_,?_⟩
  · have ht : Icc (u-δ/2) (u+δ/2) ∈ 𝓝[Icc L U] u :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (sub_lt_self _ (half_pos hδ))
        (lt_add_of_pos_right _ (half_pos hδ)))
    exact mem_of_superset (inter_mem ht self_mem_nhdsWithin) fun _ hv =>
      ⟨max_le hv.2.1 hv.1.1,le_min hv.2.2 hv.1.2⟩
  intro v hv
  apply hh
  rw [mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [(le_max_right _ _).trans hv.1,hδ],
    by linarith only [hv.2.trans (min_le_right _ _),hδ]⟩

theorem local_nonzero_pattern (hLU : L < U) (hu : u ∈ Icc L U)
    (hf : ∀ v ∈ Icc L U, AnalyticAt ℝ f ((a,0),v)) (hne : f ((a,0),u) ≠ 0) :
    ∃ l w, l ∈ Icc L U ∧ w ∈ Icc L U ∧ l < w ∧ Icc l w ∈ 𝓝[Icc L U] u ∧
      Nonempty (Pattern f a l w 0) := by
  have ht : Tendsto (fun v : ℝ => ((a,(0:ℝ)),v)) (𝓝 u) (𝓝 ((a,0),u)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨l,w,hl,hw,hlw,hm,he⟩ := angular_neighborhood hLU hu
    (ht.eventually ((hf u hu).continuousAt.eventually_ne hne))
  exact ⟨l,w,hl,hw,hlw,hm,nonzero_pattern hlw
    (fun v hv => hf v (Icc_subset_Icc hl.1 hw.2 hv)) he⟩

end UniqueCFT.Rigidity.Newton
end
