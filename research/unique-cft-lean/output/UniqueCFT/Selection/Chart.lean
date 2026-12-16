module

public import UniqueCFT.Selection.Cluster
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Local rigidity on a set of stable limiting states.
A chart constrains the two limiting endpoints of a late orbit segment.
No consistency between different charts is assumed. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Metric Set
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G U V : Set X}

/-- Bounded changes of observation time do not alter a limit in G.
The same condition applies to shifts in either direction. -/
def StableOn (Y : ℝ → X) (G : Set X) : Prop :=
  ∀ (t s : ℕ → ℝ) (x : X), x ∈ G → Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 x) →
    (∃ C : ℝ, ∀ᶠ j in atTop, |s j - t j| ≤ C) → Tendsto (Y ∘ s) atTop (𝓝 x)

/-- Endpoint identity for all late real-time intervals contained in U.
Only the endpoint limits have to be in G. -/
def EndpointRigid (Y : ℝ → X) (G U : Set X) : Prop :=
  ∀ (a b : ℕ → ℝ) (x y : X), x ∈ G → y ∈ G → Tendsto a atTop atTop →
    (∀ᶠ j in atTop, a j ≤ b j ∧ ∀ t ∈ Icc (a j) (b j), Y t ∈ U) →
    Tendsto (Y ∘ a) atTop (𝓝 x) → Tendsto (Y ∘ b) atTop (𝓝 y) → x = y

/-- Every point of G has some chart with the endpoint identity. -/
def LocalRigidity (Y : ℝ → X) (G : Set X) : Prop :=
  ∀ x ∈ G, ∃ U ∈ 𝓝 x, EndpointRigid Y G U

/-- The discrete endpoint identity on late intervals avoiding all marked times. -/
def UnmarkedRigid (Y : ℝ → X) (G : Set X) (V : ℕ → Prop) : Prop :=
  ∀ (p q : ℕ → ℕ) (x y : X), x ∈ G → y ∈ G → Tendsto p atTop atTop →
    (∀ᶠ j in atTop, p j ≤ q j ∧ ∀ n, p j ≤ n → n ≤ q j → ¬ V n) →
    Tendsto (fun j => Y (p j)) atTop (𝓝 x) →
    Tendsto (fun j => Y (q j)) atTop (𝓝 y) → x = y

theorem EndpointRigid.mono (h : EndpointRigid Y G U) (hsub : V ⊆ U) :
    EndpointRigid Y G V := by
  intro a b x y hx hy ha hseg ha' hb'
  apply h a b x y hx hy ha _ ha' hb'
  exact hseg.mono fun _ h' => ⟨h'.1, fun t ht => hsub (h'.2 t ht)⟩

theorem LocalRigidity.ball (h : LocalRigidity Y G) {x : X} (hx : x ∈ G) :
    ∃ r > 0, EndpointRigid Y G (Metric.ball x r) := by
  obtain ⟨U, hu, hrigid⟩ := h x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hu
  exact ⟨r, hr, hrigid.mono hsub⟩

theorem StableOn.forward_unit (h : StableOn Y G) {p : ℕ → ℕ} {s : ℕ → ℝ} {x : X}
    (hp : Tendsto p atTop atTop)
    (hs : ∀ᶠ j in atTop, (p j : ℝ) ≤ s j ∧ s j ≤ (p j : ℝ) + 1)
    (hx : x ∈ G) (ht : Tendsto (fun j => Y (p j)) atTop (𝓝 x)) :
    Tendsto (Y ∘ s) atTop (𝓝 x) := by
  refine h (fun j => (p j : ℝ)) s x hx (tendsto_natCast_atTop_atTop.comp hp) ht ⟨1, ?_⟩
  filter_upwards [hs] with j hj
  exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩

theorem StableOn.back_unit (h : StableOn Y G) {p : ℕ → ℕ} {s : ℕ → ℝ} {x : X}
    (hp : Tendsto p atTop atTop)
    (hs : ∀ᶠ j in atTop, (p j : ℝ) ≤ s j ∧ s j ≤ (p j : ℝ) + 1)
    (hx : x ∈ G) (ht : Tendsto (Y ∘ s) atTop (𝓝 x)) :
    Tendsto (fun j => Y (p j)) atTop (𝓝 x) := by
  have hs' : Tendsto s atTop atTop :=
    tendsto_atTop_mono' _ (hs.mono fun _ h' => h'.1) (tendsto_natCast_atTop_atTop.comp hp)
  refine h s (fun j => (p j : ℝ)) x hx hs' ht ⟨1, ?_⟩
  filter_upwards [hs] with j hj
  exact abs_le.mpr ⟨by linarith [hj.2], by linarith [hj.1]⟩

end UniqueCFT.Selection
