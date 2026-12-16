module

public import UniqueCFT.Entropy.WordPlatform
public import UniqueCFT.Entropy.WordNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Same-endpoint replacement from local openings

The algebraic step applies first to small rectangular alterations. The
geometric approximation is expressed separately as convergence of the
individual exterior and cap costs in each placement. Internal merge costs
cancel between placements.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

open Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Algebra

variable {G : Gain H}

/-- Convergence of the two individual measured costs. -/
structure Reading.Converges (a : ℕ → Reading) (b : Reading) : Prop where
  loss : Tendsto (fun n => (a n).loss) atTop (𝓝 b.loss)
  signed : Tendsto (fun n => (a n).signed) atTop (𝓝 b.signed)

theorem Reading.Converges.adjusted {a : ℕ → Reading} {b : Reading} (h : Reading.Converges a b) :
    Tendsto (fun n => (a n).adjusted) atTop (𝓝 b.adjusted) :=
  h.loss.sub h.signed

/-- The two placements of a segment change can be approximated by the
same finite sequence of rectangular alterations at each resolution. -/
def Approximates (G : Gain H) (s t : Reading × Reading) : Prop :=
  ∃ a b : ℕ → Reading × Reading,
    (∀ n, Relation.EqvGen (Step G) (a n) (b n)) ∧
    Reading.Converges (fun n => (a n).1) s.1 ∧ Reading.Converges (fun n => (a n).2) s.2 ∧
    Reading.Converges (fun n => (b n).1) t.1 ∧ Reading.Converges (fun n => (b n).2) t.2

theorem Approximates.of_chain {s t : Reading × Reading}
    (e : Relation.EqvGen (Step G) s t) : Approximates G s t :=
  ⟨fun _ => s, fun _ => t, fun _ => e,
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩, ⟨tendsto_const_nhds, tendsto_const_nhds⟩,
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩, ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩

theorem Approximates.invariant {s t : Reading × Reading} (e : Approximates G s t)
    (h : G.Chain) (hd : G.Dual) : contrast s = contrast t := by
  obtain ⟨a, b, hab, ha, ha', hb, hb'⟩ := e
  have h₁ : Tendsto (fun n => contrast (a n)) atTop (𝓝 (contrast s)) :=
    ha.adjusted.sub ha'.adjusted
  have h₂ : Tendsto (fun n => contrast (b n)) atTop (𝓝 (contrast t)) :=
    hb.adjusted.sub hb'.adjusted
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    (Eventually.of_forall (fun n => invariant_chain h hd (hab n)))

end Algebra

namespace Path

open UniqueCFT.Entropy.PulseWord.Algebra

variable {G : Gain H} {d : Path → Path → ℝ} {I : Path → ℝ}

/-- Read the two external cuts after merging the three subpaths internally. -/
def placement (d : Path → Path → ℝ) (I : Path → ℝ) (u p v : Path) : Reading :=
  ⟨d u p + d (u ++ p) v, I (u ++ p ++ v)⟩

theorem net_placement (h : MergeLaw d) (I : Path → ℝ) (u p v : Path) :
    net d I (u ++ p ++ v) = cost d u + cost d p + cost d v + (placement d I u p v).adjusted := by
  rw [net, h.cost_append, h.cost_append]
  unfold placement Reading.adjusted
  dsimp
  ring

/-- Geometric input for the replacement theorem. Each step uses the same
two end disks. The two completed paths can have different lengths. -/
def Openings (G : Gain H) (d : Path → Path → ℝ) (I : Path → ℝ) : Prop :=
  ∀ {p q : Path}, endpoint p = endpoint q → ∀ u v u' v' : Path,
    Straight (u ++ p ++ v) → Straight (u' ++ p ++ v') →
    Approximates G (placement d I u p v, placement d I u' p v')
      (placement d I u q v, placement d I u' q v')

/-- The algebraic replacement theorem with no group-completion hypothesis. -/
theorem Openings.local (ho : Openings G d I) (h : G.Chain) (hd : G.Dual) (hm : MergeLaw d) :
    Local (net d I) := by
  intro p q he u v u' v' hp hp'
  have e := (ho he u v u' v' hp hp').invariant h hd
  simp only [contrast] at e
  simp only [net_placement hm]
  linarith only [e]

/-- A tube realization and the local opening data imply the fixed-geometry
bound. All analytic and geometric inputs occur in the hypotheses. -/
theorem arm_le_of_openings {D : Path → Path → ℝ≥0∞} (h : G.Chain) (hs : G.Symmetric)
    (hd : G.Dual) (hc : G.cut.Realizes D) (hf : ∀ p q, D p q ≠ ⊤)
    (he : d = fun p q => (D p q).toReal) (ho : Openings G d I)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ (p : Path) (i : Stroke), d p [i] ≤ K * (1 + p.length : ℝ))
    (hi : Quadratic (I ∘ pulses)) {s : ℝ} {F : ℝ → ℝ} (hr : FlatRule d I s F)
    (hpos : 0 < s) {b : ℝ} (hu : CapUpper I s b)
    (m : ℕ) (hm : 0 < m) (hsym : arm d true m = arm d false m) :
    arm d true m / (2*m*s) ≤
      F (4*s) / (4*s) + net d I (pulses period) / (4*s) + b := by
  have hlaw : MergeLaw d := he.symm ▸ h.mergeLaw hs hc hf
  exact hr.arm_le hlaw (Openings.local ho h hd hlaw)
    (quadratic_net hlaw hK hb hi).growth hpos hu m hm hsym

end Path
end UniqueCFT.Entropy.PulseWord
end
