module

public import UniqueCFT.Conformal.Modular.Table.Tile.Shrink
public import UniqueCFT.Conformal.Modular.Table.AllCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approach the cone only after the fixed-speed estimate. Each pulse
row can have its own constants and dependence on the plateau width.
The sequence of chosen experiments is made inside the proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Geometry.RayCut Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Sweep UniqueCFT.Modular.Inclusion Filter MeasureTheory
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {G : Ground H}
    {R B δ g z : ℝ} {f : Profile}

/-- Arbitrarily accurate modified cap budgets at nearly extreme speeds. -/
def Series (r : RailSchedule N Ω R) (v : Vacuum Ω) (B : ℝ) (f : Profile) (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ k b, |mean τ k - R⁻¹| ≤ ε ∧ b ≤ -z + ε ∧
    Nonempty (Level r v B f τ k b)

theorem Series.of_sequence {r : RailSchedule N Ω R} {v : Vacuum Ω} {τ k e : ℕ → ℝ}
    (hm : Tendsto (fun n => mean (τ n) (k n)) atTop (𝓝 R⁻¹))
    (he : Tendsto e atTop (𝓝 0))
    (hp : ∃ᶠ n in atTop, Nonempty (Level r v B f (τ n) (k n) (-z + e n))) :
    Series r v B f z := by
  intro ε hε
  obtain ⟨n,h,h₁,h₂⟩ := (hp.and_eventually
    (((Metric.tendsto_nhds.mp hm) ε hε).and (he.eventually_le_const hε))).exists
  exact ⟨_,_,_,by simpa only [Real.dist_eq] using h₁.le,add_le_add le_rfl h₂,h⟩

variable {r : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}
    (K : Kinematics G) (D : CutData K.system) (V : RailMotion G.net G.vacuum R)
    (hd : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (hz : armSlope (netContact G.vacuum (planeNet G.net) R) = z)
    (d : Change R B f) (hs : Series r v B f z)

include K D V hd hz d hs

theorem Series.pick (hδ : 0 < δ) (L : ℝ) :
    ∃ (h τ k : ℝ) (s : Speed R h τ k), 0 < k ∧ h ≤ δ ∧
      |mean τ k - R⁻¹| ≤ δ ∧ ∃ p : Trial K.system s f,
        L ≤ p.m*h ∧ p.charge ≤ ENNReal.ofReal δ := by
  have hB := d.radius
  have hC : 0 < unitLength B := by unfold unitLength; positivity
  have hu := div_pos hδ hC
  obtain ⟨τ,k,b,hm,hb,⟨p⟩⟩ := hs _ (lt_min hδ (half_pos hu))
  have he : armSlope (netContact G.vacuum (planeNet G.net) R) + b < δ / unitLength B := by
    linarith only [hz,hb,hu,min_le_right δ (δ / unitLength B / 2)]
  obtain ⟨h,s,hh,hq⟩ := p.choose K D V hd d hδ he L
  exact ⟨h,τ,k,s,p.positive,hh,hm.trans (min_le_left _ _),hq⟩

theorem Series.marked : Nonempty (Marked K.system R f) := by
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose h τ k s hk hh hm p hp hc using fun n : ℕ =>
    hs.pick K D V hd hz d (show 0 < e n by unfold e; positivity) (n : ℝ)
  have ht : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (s n).step.le) hh he
  have hu : Tendsto (fun n => mean (τ n) (k n)) atTop (𝓝 R⁻¹) := by
    apply (tendsto_const_nhds (x := R⁻¹)).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he
    rw [dist_comm, Real.dist_eq]
    exact hm n
  let q : Geometry.RayCut.Schedule R :=
    ⟨h,τ,k,(s 0).radius,fun n => (s n).step,fun n => (s n).shoulder,
      fun n => (s n).short,hk,fun n => (s n).subluminal,ht,hu⟩
  have hl := tendsto_atTop_mono hp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg : Tendsto (fun n => (p n).charge) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal (e n)) atTop (𝓝 0) from ?_)
      (fun _ => zero_le) hc
    simpa using ENNReal.tendsto_ofReal he
  exact ⟨⟨q,p,hl,hg⟩⟩

theorem Series.physical : Nonempty (Physical K.system R f) :=
  (hs.marked K D V hd hz d).map fun p => p.physical V v.unit

end UniqueCFT.Modular.Table.Tile
end
