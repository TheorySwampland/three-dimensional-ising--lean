module

public import UniqueCFT.Selection.ChartFiber
public import UniqueCFT.Selection.ChartTrimEndpoint

/-! A local energy on a single-valued update controls all late
prefixes over a smaller magnetic neighborhood. The energy need not
be defined canonically beyond the reachable states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] {Y : ℝ → X}
    {V : Set X} {x : X} {g : ChartGrid ℕ} {z : ℕ → Z} {K D : Set Z} {T : Z → Z} {q : Z}

/-- The velocity may be estimated in any local chart. In particular
the comparison between its size and the actual displacement need only
hold in one direction. -/
def EnergyAt (D : Set Z) (T : Z → Z) (q : Z) : Prop :=
  ∃ (d : PowerControl) (E : Z → ℝ) (B : ℝ), ∀ᶠ y in 𝓝 q, |E y| ≤ B ∧
    (y ∈ D → ∃ v : ℝ, d.Step (E y) (E (T y)) v ∧ dist y (T y) ≤ d.c*v)

theorem EnergyAt.confined (h : EnergyAt D T q) (hK : IsCompact K) (hz : ∀ j, z j ∈ K)
    (ha : ∀ j k, g.shift j k = j+k) (hv : V ∈ 𝓝 x)
    (hf : g.fiber Y z x = {q})
    (hu : ∃ t : ℝ, ∀ j k, t ≤ g.time j → g.Confined Y V j (k+1) →
      z (j+k) ∈ D ∧ T (z (j+k)) = z (j+k+1)) :
    ∃ W ∈ 𝓝 x, ∃ (d : PowerControl) (E : ℕ → ℕ → ℝ),
      BoundedEnergy g Y W E ∧ HasPowerBudget g Y W d E (fun j k => z (j+k)) := by
  obtain ⟨d,E,B,he⟩ := h
  obtain ⟨U,hU,ho,hq⟩ := mem_nhds_iff.mp he
  have hs : g.fiber Y z x ⊆ U := hf ▸ singleton_subset_iff.mpr hq
  obtain ⟨W,hW,hw⟩ := ChartGrid.fiber_late hK hz ho hs
  obtain ⟨m,hm⟩ := eventually_atTop.mp hw
  obtain ⟨t,ht⟩ := hu
  have hh {j k} (hj : max t (g.time m) ≤ g.time j)
      (hc : g.Confined Y (W ∩ V) j k) : z (j+k) ∈ U := by
    apply hm _ (((g.time_strict ha).le_iff_le.mp ((le_max_right _ _).trans hj)).trans
      (Nat.le_add_right j k))
    rw [← ha]
    exact (hc _ (right_mem_Icc.mpr (g.time_le_shift j k))).1
  refine ⟨W ∩ V,inter_mem hW hv,d,fun j k => E (z (j+k)),
    ⟨B,max t (g.time m),0,fun _ _ hj _ hc => (hU (hh hj hc)).1⟩,
    fun _ => 0,max t (g.time m),0,tendsto_const_nhds,?_⟩
  intro j l k hj _ _ hc
  have he' (r : ℕ) (hr : r ∈ Finset.Ico l k) :
      ∃ v : ℝ, d.Step (E (z (j+r))) (E (z (j+(r+1)))) v ∧
        dist (z (j+r)) (z (j+(r+1))) ≤ d.c*v := by
    have h₀ := g.confined_prefix hc (show r+1 ≤ k from (Finset.mem_Ico.mp hr).2)
    have h₁ := hU (hh hj (g.confined_prefix h₀ (Nat.le_succ r)))
    have h₂ := ht j r ((le_max_left _ _).trans hj) (fun t hmem => (h₀ t hmem).2)
    rw [← Nat.add_assoc,← h₂.2]
    exact h₁.2 h₂.1
  choose! v hstep using he'
  refine ⟨v,fun _ => 0,fun r hr => ?_,by simp⟩
  simpa only [abs_zero,add_zero] using hstep r hr

end UniqueCFT.Selection
end
