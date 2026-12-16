module

public import UniqueCFT.Conformal.Modular.Table.Tile.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shrink the pulse step at a fixed speed. The signed period term
vanishes before the speed is allowed to approach the cone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Entropy.Pulse Entropy.PulseWord Entropy.PulseWord.Algebra
open Entropy.Sweep UniqueCFT.Modular.Inclusion Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {G : Ground H}
    {R h τ k b B δ g : ℝ} {f : Profile} {r : RailSchedule N Ω R} {v : Vacuum Ω}

open Classical in
def measured (r : RailSchedule N Ω R) (v : Vacuum Ω) (h τ k : ℝ) :=
  if hs : Speed R h τ k then (r.scale v hs).signed else 0

theorem measured_eq (r : RailSchedule N Ω R) (v : Vacuum Ω) (s : Speed R h τ k) :
    measured r v h τ k = (r.scale v s).signed := by
  rw [measured, dite_eq_left s]

/-- One speed and perturbation. The cap estimate is only needed on
sufficiently small step sizes. Its error may depend on this speed. -/
structure Level (r : RailSchedule N Ω R) (v : Vacuum Ω) (B : ℝ) (f : Profile)
    (τ k b : ℝ) where
  positive : 0 < k
  step : ℕ → ℝ
  cap : ℕ → ℝ
  error : ℕ → ℝ
  multiplier : ℝ
  factor : 0 < multiplier
  small : Tendsto step atTop (𝓝[>] 0)
  negligible : Tendsto (fun n => error n / step n) atTop (𝓝 0)
  cap_limit : Tendsto cap atTop (𝓝 b)
  data : ∀ᶠ n in atTop, ∃ s : Speed R (step n) τ k,
    Tested r v s ∧ Modified r v s B f (cap n) ∧
      Path.Short (entries N Ω R (step n) τ k) (r.scale v s).signed
        (flatCost N Ω R) (multiplier * step n) (error n)

namespace Level
section

variable (p : Level r v B f τ k b)

theorem rate (hd : ArmLaw (netContact Ω (planeNet N) R) g) :
    Tendsto (fun n => baseRate (entries N Ω R (p.step n) τ k)
      (measured r v (p.step n) τ k) (p.step n) (flatCost N Ω R) + p.cap n)
      atTop (𝓝 (armSlope (netContact Ω (planeNet N) R) + b)) := by
  have hx := Path.period_tendsto (D := fun n => entries N Ω R (p.step n) τ k)
    (Z := fun n => measured r v (p.step n) τ k)
    hd.tendsto_slope p.small p.factor p.negligible
    (p.data.mono fun _ h => (h.choose_spec.1.fixed hd).choose_spec.merge)
    (p.data.mono fun _ h => by
      obtain ⟨s,_,_,he⟩ := h
      rw [measured_eq r v s]
      exact he)
  have ht := ((Path.rate_at_mul hd.tendsto_slope p.small (by norm_num : (0:ℝ) < 4)).add hx).add
    p.cap_limit
  rw [add_zero] at ht
  exact ht

end
variable {r : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}
    (p : Level r v B f τ k b)

include p in
theorem choose (K : Kinematics G) (D : CutData K.system) (V : RailMotion G.net G.vacuum R)
    (hd : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (d : Change R B f) (hδ : 0 < δ)
    (he : armSlope (netContact G.vacuum (planeNet G.net) R) + b < δ / unitLength B)
    (L : ℝ) :
    ∃ (h : ℝ) (s : Speed R h τ k), h ≤ δ ∧
      ∃ q : Trial K.system s f, L ≤ q.m*h ∧ q.charge ≤ ENNReal.ofReal δ := by
  obtain ⟨n,hr,ht,s,hs,hu,_⟩ := (((p.rate hd).eventually_lt_const he).and
    (((tendsto_nhdsWithin_iff.mp p.small).1.eventually_le_const (lt_min hδ one_pos)).and
      p.data)).exists
  rw [measured_eq r v s] at hr
  exact ⟨p.step n,s,ht.trans (min_le_left _ _),fixed_choice K D V hd d hs p.positive
    (ht.trans (min_le_right _ _)) hu hδ hr L⟩

end Level
end UniqueCFT.Modular.Table.Tile
end
