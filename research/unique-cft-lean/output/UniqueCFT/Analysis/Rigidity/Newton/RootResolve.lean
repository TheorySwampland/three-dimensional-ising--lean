module

public import UniqueCFT.Analysis.Rigidity.Newton.RootPatch
public import UniqueCFT.Analysis.Rigidity.Newton.DataPattern
public import UniqueCFT.Analysis.Rigidity.Newton.Choose
import UniqueCFT.Analysis.Rigidity.Newton.Shift
import UniqueCFT.Analysis.Rigidity.Newton.CoverEnlarge
import Mathlib.Tactic.Positivity

/-! Resolve a root on a fixed interval. A nonzero lower coefficient
rules out full multiplicity anywhere on that interval. If all lower
coefficients vanish on the observed set, detection gives the
centered analytic family to which the Newton reduction applies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {b : E × ℝ → ℝ} {a : E} {u L U : ℝ} {m : ℕ} {A : Set E}

theorem RootPatch.drop (p : RootPatch f a L U m b) (ih : Solves A m)
    (ha : a ∈ A) (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hn : ¬∀ j < m+1, coeff (shifted b f) j (a,0) = 0) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Pattern f y L U (m+1)) := by
  have h (v : ℝ) (hv : v ∈ Icc L U) : ∃ k ≤ m, jet f k ((a,0),v) ≠ 0 := by
    by_contra! hz
    have he := p.unique _ hv (hz m le_rfl)
    subst v
    apply hn
    intro j hj
    have hj' := hz j (Nat.le_of_lt_succ hj)
    rw [jet_at_center p.center (p.analytic _ hv)] at hj'
    exact (mul_eq_zero.mp hj').resolve_left (by positivity)
  exact (ih ha hd (p.inside.1.trans p.inside.2) p.analytic p.left p.right h).mono
    fun _ h => ⟨h.1,⟨(Classical.choice h.2).mono (Nat.le_succ _)⟩⟩

theorem RootPatch.extend (p : RootPatch f a L U m b) (hc : Centered (shifted b f) a m)
    (hp : CenterPattern (shifted b f) a m) : Nonempty (Pattern f a L U (m+1)) := by
  obtain ⟨ρ,hρ,P,hB⟩ := hp
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt p.inside.1
    (sub_lt_self (b (a,0)) hρ))
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min p.inside.2
    (lt_add_of_pos_right (b (a,0)) hρ))
  obtain ⟨hL,h₁⟩ := max_lt_iff.mp hl
  obtain ⟨hU,h₂⟩ := lt_min_iff.mp hw'
  obtain ⟨q⟩ := P.shift p.center hB hl' hw h₁ h₂
  apply q.enlarge hL hU (hl'.trans hw) p.analytic
  intro v hv hh hz
  have he := p.collar v hv (fun j hj => (hc.lower j hj).self_of_nhds) hz
  exact hh (he.symm ▸ (show b (a,0) ∈ Ioo l w from ⟨hl',hw⟩))

theorem RootPatch.resolve (ih : Solves A m) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hp : ∀ᶠ y in 𝓝 a, RootPatch f y L U m b) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Pattern f y L U (m+1)) := by
  let P (y : E) := ∀ j < m+1, coeff (shifted b f) j (y,0) = 0
  by_cases h : ∀ᶠ y in 𝓝 a, y ∈ A → P y
  · have p := hp.self_of_nhds
    have h₀ := p.analytic _ (Ioo_subset_Icc_self p.inside)
    have hf : AnalyticAt ℝ (shifted b f) ((a,0),0) :=
      analytic_shifted (by rw [add_zero]; exact h₀) p.center
    have hn := p.leading
    rw [jet_at_center p.center h₀] at hn
    have hl (j : ℕ) (hj : j < m+1) :
        ∀ᶠ y in 𝓝 a, coeff (shifted b f) j (y,0) = 0 :=
      hd.self_of_nhds ha (fun y => coeff (shifted b f) j (y,0))
        ((analytic_coeff hf j).comp (f := fun y => (y,0)) (x := a)
          (analyticAt_id.prod analyticAt_const))
        (h.mono fun _ he hy => he hy j hj)
    have hc : Centered (shifted b f) a m := ⟨⟨hf,right_ne_zero_of_mul hn,hl⟩,p.missing⟩
    have hm : ∃ᶠ y in 𝓝 a, y ∈ A ∧ CenterPattern (shifted b f) y m := by
      apply frequent_chain (hc.resolve ha hd)
      filter_upwards [eventually_eventually_nhds.mpr hd] with y hdy hy
      exact (Classical.choice hy.2).pattern hy.1 hdy ih
    apply (hm.and_eventually (hp.and hc.near)).mono
    rintro y ⟨⟨hy,hP⟩,py,hcy⟩
    exact ⟨hy,py.extend hcy hP⟩
  have hh : ∃ᶠ y in 𝓝 a, y ∈ A ∧ ¬ P y := by
    simpa only [not_eventually,not_imp] using h
  apply frequent_chain hh
  filter_upwards [hp,eventually_eventually_nhds.mpr hd] with y py hdy hy
  exact py.drop ih hy.1 hdy hy.2

theorem local_full [FiniteDimensional ℝ E] (ih : Solves A m)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hu : u ∈ Ioo L U) (hf : AnalyticAt ℝ f ((a,0),u))
    (hz : jet f m ((a,0),u) = 0) (hn : jet f (m+1) ((a,0),u) ≠ 0) :
    LocalPattern A f a u L U (m+1) := by
  obtain ⟨l,w,hl,hw,⟨h₁,h₂⟩,b,hp⟩ := root_patch hu hf hz hn
  refine ⟨l,w,hl,hw,h₁.trans h₂,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h₁ h₂),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hp,eventually_eventually_nhds.mpr hd]
    with y py hdy hy
  exact RootPatch.resolve ih hy hdy py

end UniqueCFT.Rigidity.Newton
end
