module

public import UniqueCFT.Entropy.Pulse.Signed
public import UniqueCFT.Entropy.Pulse.Window

/-!
# Constructing signed measurements from one remote exhaustion

Initial windows may intersect the changed part of a rail. The starting
index of the usable tail is chosen separately for each comparison.
The quantitative input is one finite exterior charge and a separated
auxiliary wedge at each sufficiently late truncation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι : Type*} [Preorder ι] {Z : ℕ → VonNeumannAlgebra H}

theorem Clears.comp {X : VonNeumannAlgebra H} (h : Clears X Z)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) : Clears X (Z ∘ f) := by
  intro a ha
  apply mem_limitHull.mpr
  intro b hb
  apply mem_limitHull.mp (h ha)
  intro c hc
  obtain ⟨d, K, hd, hk, ht⟩ := (show Approx (fun n => truncateRail X (Z n)) c from hc)
  exact hb c ⟨d ∘ f, K, fun n => hd (f n), fun n => hk (f n),
    fun x => ⟨(ht x).1.comp hf, (ht x).2.comp hf⟩⟩

/-- Geometric and one-sided bounds used before the signed charge has
been defined. In particular, no mixed-increment symmetry is assumed. -/
structure RailWindows (Ω : H) (r : RailData H ι) (Z : ℕ → VonNeumannAlgebra H) : Prop where
  antitone : Antitone Z
  tests : ∀ n, Nonempty (TailTests (Z n) Z)
  inside : ∀ i, ∀ᶠ n in atTop, Z n ≤ r.lower i
  clears : ∀ i, Clears (r.lower i) Z
  reserve : ∀ i, ∀ᶠ n in atTop, Cyclic (truncateRail (r.lower i) (Z n)) Ω
  exterior : ∀ i, Cyclic (r.lower i).commutant Ω
  upper : ∀ i, (spatialGain Ω).test (r.upper i)
  rejoin : ∀ {i j}, i ≤ j → ∃ T, Apart T (r.upper j) ∧ join T (r.upper j) = (r.lower i).commutant
  once : ∀ {i j}, i ≤ j → ∃ n, chargeAt Ω (r.lower j).commutant (r.lower i).commutant (Z n) ≠ ⊤
  window : ∀ {i j}, i ≤ j → ∀ᶠ n in atTop, ∃ R : VonNeumannAlgebra H, R ≤ r.upper j ∧
    FiniteInfo Ω R (truncateRail (r.lower i) (Z n)) ∧ chargeAt Ω R (r.upper j) (r.lower i) ≠ ⊤
  upper_finite : ∀ {i j}, i ≤ j →
    chargeAt Ω (r.upper i) (r.upper j) (join (r.lower i) r.cap) ≠ ⊤
  lower_finite : ∀ {i j}, i ≤ j →
    chargeAt Ω (r.lower i) (r.lower j) (join (r.upper j) r.cap) ≠ ⊤

namespace RailWindows

variable {r : RailData H ι} (w : RailWindows Ω r Z) {i j k : ι}

include w in
theorem closedOver (hij : i ≤ j) : ClosedOver (r.lower i) (r.upper j) := by
  obtain ⟨T,ht,he⟩ := w.rejoin hij
  exact closedOver_of_rejoin ((r.apart j).symm.mono (r.lower_mono hij) le_rfl) ht he

variable [SeparableSpace H]

include w in
theorem mixed (v : Vacuum Ω) (hij : i ≤ j) (hjk : j ≤ k) :
    Balanced Ω (r.upper j) (r.upper k) (r.lower i) (r.lower j) := by
  obtain ⟨m,hm⟩ := w.once hij
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (((w.inside i).and (w.reserve i)).and (eventually_ge_atTop m))
  let a := (w.tests n).some
  let t : RailTail Ω (r.lower i) (r.lower j) := {
    subset := r.lower_mono hij
    large := Z n
    tail := Z ∘ (fun k => k + n)
    inside := (hn n le_rfl).1.1
    smaller := fun k => w.antitone (Nat.le_add_left n k)
    test := fun k => ⟨_, (w.tests (k+n)).some.matrices⟩
    first := (w.clears i).comp (tendsto_add_atTop_nat n)
    second := (w.clears j).comp (tendsto_add_atTop_nat n)
    localTests := ⟨a.seq, a.matrices, fun l =>
      (tendsto_add_atTop_nat n).eventually (a.separate l)⟩
    finite := ne_top_of_le_ne_top hm (chargeAt_mono _ _ _ (w.antitone (hn n le_rfl).2)) }
  exact t.balanced_of_window v (r.upper_mono hjk)
    ((r.apart k).mono le_rfl (r.lower_mono hjk)) (w.upper j) (w.upper k)
    (w.closedOver hij) (w.closedOver (hij.trans hjk)) (w.closedOver (le_refl j))
    (w.closedOver hjk) (r.lower_test i) (r.lower_test j) (w.exterior j)
    (fun l => (hn (l+n) (Nat.le_add_left n l)).1.2)
    ((tendsto_add_atTop_nat n).eventually (w.window hjk))

/-- The same geometric rails now carry a well-defined signed measurement. -/
def family (w : RailWindows Ω r Z) (v : Vacuum Ω) : RailFamily Ω ι where
  toRailData := r
  mixed := fun hij hjk => w.mixed v hij hjk
  finite := fun hij => ENNReal.add_ne_top.mpr ⟨w.upper_finite hij, w.lower_finite hij⟩

end RailWindows
end UniqueCFT.Entropy.PulseWord.Algebra
end
