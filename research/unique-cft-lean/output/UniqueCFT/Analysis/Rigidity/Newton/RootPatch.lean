module

public import UniqueCFT.Analysis.Rigidity.Newton.MovingCenter
public import UniqueCFT.Analysis.Rigidity.Newton.LocalDrop

/-! A single fixed angular interval works for all close base points.
Multiplicity can drop there, but any root of maximal multiplicity
must be on the moving center. If that multiplicity persists the
leading coefficient also excludes all other roots. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {a : E} {u L U : ℝ} {m : ℕ}

structure RootPatch (f : (E × ℝ) × ℝ → ℝ) (a : E) (L U : ℝ) (m : ℕ)
    (b : E × ℝ → ℝ) : Prop where
  inside : b (a,0) ∈ Ioo L U
  center : AnalyticAt ℝ b (a,0)
  missing : ∀ᶠ x in 𝓝 (a,(0:ℝ)), coeff (shifted b f) m x = 0
  left : f ((a,0),L) ≠ 0
  right : f ((a,0),U) ≠ 0
  analytic : ∀ v ∈ Icc L U, AnalyticAt ℝ f ((a,0),v)
  leading : jet f (m+1) ((a,0),b (a,0)) ≠ 0
  unique : ∀ v ∈ Icc L U, jet f m ((a,0),v) = 0 → v = b (a,0)
  collar : ∀ v ∈ Icc L U, (∀ j < m+1, coeff (shifted b f) j (a,0) = 0) →
    f ((a,0),v) = 0 → v = b (a,0)

theorem root_patch [FiniteDimensional ℝ E] (hu : u ∈ Ioo L U)
    (hf : AnalyticAt ℝ f ((a,0),u)) (hz : jet f m ((a,0),u) = 0)
    (hn : jet f (m+1) ((a,0),u) ≠ 0) :
    ∃ l w, l ∈ Icc L U ∧ w ∈ Icc L U ∧ u ∈ Ioo l w ∧
      ∃ b, ∀ᶠ y in 𝓝 a, RootPatch f y l w m b := by
  obtain ⟨b,hb,hba,hm,hj⟩ := moving_center hf hz hn
  have hfa : AnalyticAt ℝ f ((a,0),b (a,0)) := by rwa [hba]
  have hna : jet f (m+1) ((a,0),b (a,0)) ≠ 0 := by rwa [hba]
  have hc := center_collar hb hfa hna
  rw [hba] at hc
  have h := hf.eventually_analyticAt.and
    (((analytic_jet hf (m+1)).continuousAt.eventually_ne hn).and (hj.and hc))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨x,z,⟨hx,hz⟩,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (inter_mem ht (Ioo_mem_nhds hu.1 hu.2))
      (eventually_nhdsWithin_iff.mp (punctured hf hn)))
  obtain ⟨l,hxl,hl⟩ := exists_between hx
  obtain ⟨w,hw,hwz⟩ := exists_between hz
  have hlw := hl.trans hw
  have he (v : ℝ) (hv : v ∈ Icc l w) := hr
    (show v ∈ Ioo x z from ⟨hxl.trans_le hv.1,hv.2.trans_lt hwz⟩)
  have hq (y : E × ℝ) (hy : y ∈ s) (v : ℝ) (hv : v ∈ Icc l w) :=
    hst (show (y,v) ∈ s ×ˢ t from ⟨hy,(he v hv).1.1⟩)
  have ht' : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hv (v : ℝ) (hv : v ∈ Icc l w) (hne : v ≠ u) :
      ∀ᶠ y in 𝓝 a, f ((y,0),v) ≠ 0 :=
    (ht'.prodMk_nhds tendsto_const_nhds).eventually
      ((hq _ (mem_of_mem_nhds hs) v hv).1.continuousAt.eventually_ne ((he v hv).2 hne))
  have h₁ := left_mem_Icc.mpr hlw.le
  have h₂ := right_mem_Icc.mpr hlw.le
  have h₃ : Ioo l w ∈ 𝓝 (b (a,0)) := by rw [hba]; exact Ioo_mem_nhds hl hw
  refine ⟨l,w,Ioo_subset_Icc_self (he _ h₁).1.2,Ioo_subset_Icc_self (he _ h₂).1.2,⟨hl,hw⟩,b,?_⟩
  filter_upwards [ht'.eventually hs,ht'.eventually hb.eventually_analyticAt,
    ht'.eventually (eventually_eventually_nhds.mpr hm),hv l h₁ hl.ne,hv w h₂ hw.ne',
    ht'.eventually (hb.continuousAt.eventually h₃)] with y hy hb' hm' hl' hw' hi
  exact ⟨hi,hb',hm',hl',hw',fun v h => (hq _ hy v h).1,
    (hq _ hy _ (Ioo_subset_Icc_self hi)).2.1,fun v h => (hq _ hy v h).2.2.1,
    fun v h => (hq _ hy v h).2.2.2⟩

end UniqueCFT.Rigidity.Newton
end
