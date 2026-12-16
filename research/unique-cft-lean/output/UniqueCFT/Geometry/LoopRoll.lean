module

public import UniqueCFT.Geometry.Collar

/-! Passage from a rolling comparison of interior caps to the tested
loop. The receiving cutoff can depend on the sending cutoff, and the
late mesh threshold can depend on both. No convergence of a fixed
interior pressure is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory Real Set
open scoped Topology

namespace LoopColumn

variable {Ω X : Type*} [MeasurableSpace Ω] (q : LoopColumn Ω X)

def contact : ℝ := ∫ z, (q.s z).entropy.observable ∂q.μ

def interior (b : ℝ) : ℝ := ∫ z, (q.s z).interior b ∂q.μ

private theorem at_pi (x : LoopSweep X) : x.fixed π = x.entropy.observable := by
  simp [LoopSweep.fixed, LoopSweep.interior, Cap.interior, show π - π / 2 = π / 2 by ring]

theorem contact_test : Tested q.μ (fun z => (q.s z).entropy.observable) q.contact := by
  refine ⟨?_,rfl⟩
  simpa only [at_pi] using q.integrable π ⟨pi_pos, le_rfl⟩

theorem interior_test {b : ℝ} (hb : b ∈ Ioc 0 π) :
    Tested q.μ (fun z => (q.s z).interior b) (q.interior b) := by
  refine ⟨?_, rfl⟩
  simpa only [Pi.sub_def, LoopSweep.fixed, sub_sub_cancel] using
    (q.contact_test.integrable.sub (q.integrable b hb))

theorem fixed_eq {b : ℝ} (hb : b ∈ Ioc 0 π) :
    q.fixed b = q.contact - q.interior b :=
  (q.contact_test.sub (q.interior_test hb)).value

theorem interior_anti : AntitoneOn q.interior (Ioc 0 π) := by
  intro a ha b hb hab
  have h := q.mono ha hb hab
  rw [q.fixed_eq ha, q.fixed_eq hb] at h
  linarith only [h]

theorem interior_nonneg {b : ℝ} (hb : b ∈ Ioc 0 π) : 0 ≤ q.interior b := by
  have h := q.mono hb ⟨pi_pos,le_rfl⟩ hb.2
  rw [q.fixed_eq hb] at h
  have he : q.fixed π = q.contact := by simp only [fixed,at_pi,contact]
  rw [he] at h
  linarith only [h]

end LoopColumn

namespace Collar

variable {Ω X Ω' X' ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {l : Filter ι} {m : Filter κ} {y z : ι × κ → ℝ}

theorem eventual_upper (p : Collar Ω X l m y) {d : ℝ} (hd : d ∈ Ioc 0 π) :
    ∀ᶠ ik in l.curry m, y ik ≤ (p.column ik.2).fixed d := by
  apply eventually_curry_iff.mpr
  filter_upwards [p.small.eventually (Ioc_mem_nhdsGT hd.1), eventually_curry_iff.mp p.measured]
    with i (hi : p.angle i ∈ Ioc 0 d) hs
  filter_upwards [hs] with k hk
  obtain ⟨_,h,_⟩ := hk.bounds ⟨hi.1,hi.2.trans hd.2⟩
  have he : p.angle i/3 ≤ d := by linarith only [hi.1,hi.2]
  exact h.trans ((p.column k).mono ⟨by linarith only [hi.1],he.trans hd.2⟩ hd he)

/-- Each sending cap with a fixed cutoff can be compared to a
receiving cap with some possibly smaller positive cutoff. -/
def Rolls (m : Filter κ) (p : κ → LoopColumn Ω X) (q : κ → LoopColumn Ω' X') : Prop :=
  ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∃ d ∈ Ioc (0:ℝ) π, ∀ᶠ k in m,
    (p k).interior b ≤ (q k).interior d + ε

theorem difference_le (p : Collar Ω X l m y) (q : Collar Ω' X' l m z)
    (hc : Tendsto (fun k => (p.column k).contact - (q.column k).contact) m (𝓝 0))
    (hr : Rolls m q.column p.column) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ik in l.curry m, y ik - z ik < ε := by
  have h₃ : 0 < ε / 3 := by positivity
  obtain ⟨b,hb,hz,he⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Ioc 0 π from
    Ioc_mem_nhdsGT pi_pos).and ((q.delete h₃).and hr)).exists
  obtain ⟨d,hd,hh⟩ := he _ h₃
  have ht : Tendsto (Prod.snd : ι × κ → κ) (l.curry m) m :=
    tendsto_snd.mono_left curry_le_prod
  filter_upwards [p.eventual_upper hd,hz,ht.eventually hh,
    ht.eventually (hc.eventually_lt_const h₃)] with ik hu hv h₁ h₂
  rw [fixed, LoopColumn.fixed_eq _ hb] at hv
  rw [LoopColumn.fixed_eq _ hd] at hu
  linarith only [hu,(abs_lt.mp hv).1,h₁,h₂]

theorem difference_of_rolls (p : Collar Ω X l m y) (q : Collar Ω' X' l m z)
    (hc : Tendsto (fun k => (p.column k).contact - (q.column k).contact) m (𝓝 0))
    (hp : Rolls m p.column q.column) (hq : Rolls m q.column p.column) :
    Tendsto (fun ik => y ik - z ik) (l.curry m) (𝓝 0) := by
  have hc' : Tendsto (fun k => (q.column k).contact - (p.column k).contact) m (𝓝 0) := by
    simpa only [neg_sub,neg_zero] using hc.neg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [p.difference_le q hc hq hε,q.difference_le p hc' hp hε] with ik h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith only [h₂],h₁⟩

end Collar
end UniqueCFT.Geometry
end
