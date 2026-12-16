module

public import UniqueCFT.Analysis.Rigidity.Newton.Choose
public import UniqueCFT.Analysis.Rigidity.Newton.TrackRegular
public import UniqueCFT.Analysis.Rigidity.Newton.Root
public import UniqueCFT.Analysis.Rigidity.RegularChart
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Combining angular resolution with the contraction on the
transverse square. The orientation is chosen once, before the common
selection of ordered tracks in all four closed sectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set Metric
open scoped Topology

structure Engine (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  resolve : ∀ A : Set E, Resolves A
  contract : ∀ {v : E × Pair → ℝ} (a : E), (∀ x, 0 ≤ v x) →
    (∀ᶠ y in 𝓝 a, v (y,0) = 0) →
    ∀ p : ∀ i : Sector, Targets (i.slice v) a (-1) 1,
      (∀ i, ∃ r K : ℝ, Regular (p i).B a r K) →
      LocalContraction (fun z : E × Pair => v (a+z.1,z.2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Set E} {a : E} {v : E × Pair → ℝ}

theorem equiv_image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) {w : F → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : LocalContraction (w ∘ L)) : LocalContraction w :=
  h.image_of_strict (L := L) hw (map_zero L) (L : E →L[ℝ] F).hasStrictFDerivAt

theorem Engine.ready (e : Engine E) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hn : ∀ x, 0 ≤ v x) (hz : ∀ᶠ y in 𝓝 a, v (y,0) = 0)
    (p : ∀ i : Sector, Targets (i.slice v) a (-1) 1) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ LocalContraction (fun z : E × Pair => v (y+z.1,z.2)) := by
  apply ((Targets.simultaneous (f := fun i : Sector => i.slice v) p ha hd).and_eventually
    (eventually_eventually_nhds.mpr hz)).mono
  rintro y ⟨⟨hy,r,K,h⟩,hz'⟩
  choose q _ hq using h
  exact ⟨hy,e.contract y hn hz' q (fun i => ⟨r,K,hq i⟩)⟩

theorem Engine.prepared (e : Engine E) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hn : ∀ x, 0 ≤ v x) (hz : ∀ᶠ y in 𝓝 a, v (y,0) = 0)
    {n : ℕ} (hp : ∀ i : Sector, Prepared (i.slice v) a n) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ LocalContraction (fun z : E × Pair => v (y+z.1,z.2)) := by
  apply frequent_chain (choose_all (fun i : Sector => i.slice v) hp (e.resolve A) ha hd)
  filter_upwards [eventually_eventually_nhds.mpr hd,eventually_eventually_nhds.mpr hz]
    with y hd' hz' hy
  exact e.ready hy.1 hd' hn hz' (Classical.choice hy.2)

theorem Engine.near (e : Engine E) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hv : AnalyticAt ℝ v (a,0)) (hn : ∀ x, 0 ≤ v x)
    (hz : ∀ᶠ y in 𝓝 a, v (y,0) = 0) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ LocalContraction (fun z : E × Pair => v (y+z.1,z.2)) := by
  by_cases h : ∀ᶠ x in 𝓝 (a,(0:Pair)), v x = 0
  · apply frequently_nhds_iff.mpr
    intro s hs _
    refine ⟨a,hs,ha,?_⟩
    have ht : Tendsto (fun z : E × Pair => (a+z.1,z.2)) (𝓝 0) (𝓝 (a,0)) := by
      have hc : Continuous (fun z : E × Pair => (a+z.1,z.2)) :=
        (continuous_const.add continuous_fst).prodMk continuous_snd
      simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using hc.tendsto 0
    apply (localContraction_of_zero (f := fun _ : E × Pair => (0:E × Pair))
      (.of_forall fun _ => rfl)).compare (fun _ => norm_nonneg _) (fun _ => hn _) le_rfl
    filter_upwards [ht.eventually h] with z he
    simp only [he,norm_zero,mul_zero,le_refl,and_self]
  apply frequent_chain (extract hv (hd.self_of_nhds ha) h)
  filter_upwards [eventually_eventually_nhds.mpr hd,eventually_eventually_nhds.mpr hz]
    with y hd' hz' hy
  obtain ⟨hy,P,n,hp⟩ := hy
  have hi : ∀ᶠ w in 𝓝 y, oriented v P (w,0) = 0 := by
    simpa only [oriented,map_zero] using hz'
  apply (e.prepared hy hd' (v := oriented v P) (fun _ => hn _) hi hp).mono
  rintro w ⟨hw,hc⟩
  exact ⟨hw,equiv_image ((ContinuousLinearEquiv.refl ℝ E).prodCongr P)
    (w := fun z : E × Pair => v (w+z.1,z.2)) (fun _ => hn _) hc⟩

end UniqueCFT.Rigidity.Newton
end
