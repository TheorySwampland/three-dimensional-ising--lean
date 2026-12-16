module

public import UniqueCFT.Entropy.Repair.Bracket
public import UniqueCFT.Entropy.SweepContinuity
public import UniqueCFT.Entropy.SweepMean
public import UniqueCFT.Geometry.ArcBoundary

/-! Stability of the orientation-averaged root against simultaneous
motion of the root and of the conditioning window. A finite family of
supporting circles excludes ties at almost every orientation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Sweep Geometry Geometry.CapGraph Set Filter Metric MeasureTheory
open scoped Topology

variable {g : CapGraph} {C : Set (ℂ × ℝ)} {A : Set ℂ}

theorem window_body (g : CapGraph) : Window g.body :=
  ⟨g.measurable_body, (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * g.T)).subset
    (fun _ hz => by rw [mem_closedBall, dist_zero_right]; exact g.bounded hz)⟩

theorem turn_eq (h : ℝ) (z : ℂ) : turn h z = rotation (Circle.exp (-h)) z := rfl

theorem window_moved (g : CapGraph) (h : ℝ) : Window (g.moved h) := by
  refine ⟨g.measurable_body.preimage (rotation (Circle.exp (-h))).continuous.measurable,
    (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * g.T)).subset ?_⟩
  intro z hz
  rw [mem_closedBall, dist_zero_right, ← turn_norm h z]
  exact g.bounded hz

theorem average_moved (S : Finset Site → ℝ) (g : CapGraph) (h : ℝ) :
    Sweep.average S (g.moved h) = Sweep.average S g.body :=
  average_rotate _ (window_body _) (window_moved _ _) (Circle.exp (-h)) (fun _ => Iff.rfl)

/-- A comparison window includes all common points and no points
outside the union. -/
structure Between (g : CapGraph) (F : ℝ → Set ℂ) : Prop where
  window : ∀ h, Window (F h)
  lower : ∀ h, g.body ∩ g.moved h ⊆ F h
  upper : ∀ h, F h ⊆ g.body ∪ g.moved h

theorem fixed (g : CapGraph) : Between g (fun _ => g.body) :=
  ⟨fun _ => window_body _, fun _ => inter_subset_left, fun _ => subset_union_left⟩

theorem rotating (g : CapGraph) : Between g g.moved :=
  ⟨window_moved g, fun _ => inter_subset_right, fun _ => subset_union_right⟩

theorem common (g : CapGraph) : Between g (fun h => g.body ∩ g.moved h) :=
  ⟨fun _ => (window_body g).inter (window_moved g _), fun _ => Subset.rfl,
    fun _ => inter_subset_left.trans subset_union_left⟩

variable {F : ℝ → Set ℂ} {p : ℝ → ℂ} {z : ℂ}

theorem Between.eventually_mem (f : Between g F) (hp : Tendsto p (𝓝[>] 0) (𝓝 z))
    (hz : ∀ᶠ w in 𝓝 z, w ∈ g.body ↔ z ∈ g.body) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), p h ∈ F h ↔ z ∈ g.body := by
  filter_upwards [hp.eventually hz, (turn_limit hp).eventually hz] with h ha hb
  exact ⟨fun ht => (f.upper h ht).elim ha.mp hb.mp, fun ht => f.lower h ⟨ha.mpr ht, hb.mpr ht⟩⟩

theorem Between.box (f : Between g F) (a : Circle) {w : ℂ} {D : ℝ} (hw : ‖w‖ ≤ D) (h : ℝ) :
    environment (F h) a w ⊆ Sweep.box (2 * g.T + D) := by
  intro i hi
  have hu := (mem_env (f.window h) _ _ _).mp hi
  have ht : ‖w + rotation a (embed i)‖ ≤ 2 * g.T := by
    rcases f.upper h hu.2 with hh | hh
    · exact g.bounded hh
    rw [← turn_norm h]
    exact g.bounded hh
  apply mem_box_of_norm_le
  have hv := norm_sub_le (w + rotation a (embed i)) w
  rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map] at hv
  exact hv.trans (add_le_add ht hw)

theorem Between.environments (f : Between g F) (hp : Tendsto p (𝓝[>] 0) (𝓝 z))
    (a : Circle) (hs : ∀ i : Site, i ≠ 0 → ∀ᶠ w in 𝓝 (z + rotation a (embed i)),
      w ∈ g.body ↔ z + rotation a (embed i) ∈ g.body) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), environment (F h) a (p h) = environment g.body a z := by
  let T := Sweep.box (2 * g.T + (‖z‖ + 1))
  have ht : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i ∈ T,
      i ∈ environment (F h) a (p h) ↔ i ∈ environment g.body a z := by
    apply (eventually_all_finset T).mpr
    intro i _
    by_cases hi : i = 0
    · simp only [mem_env (f.window _), mem_env (window_body g), hi, ne_eq, not_true_eq_false,
        false_and, iff_self, eventually_true]
    filter_upwards [f.eventually_mem (hp.add_const (rotation a (embed i))) (hs i hi)] with h hh
    rw [mem_env (f.window h), mem_env (window_body g), hh]
  filter_upwards [ht, hp.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with h hh hw
  ext i
  exact ⟨fun hi => (hh i (f.box a (le_of_lt hw) h hi)).mp hi,
    fun hi => (hh i ((fixed g).box a (le_of_lt (lt_add_one ‖z‖)) 0 hi)).mpr hi⟩

end UniqueCFT.Entropy.Repair
end
