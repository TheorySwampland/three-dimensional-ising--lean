module

public import UniqueCFT.Conformal.Modular.Table.Tile.Bound
public import UniqueCFT.Conformal.Modular.Table.Tile.Rate
public import UniqueCFT.Conformal.Pressure.Turn
import Mathlib.Tactic.Positivity

/-! Simultaneous changes dominate the sum of individual observations.
A single marked change inherits the small charge with the whole
original exterior retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Pressure UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {G : Ground H} {R h τ k B δ : ℝ}
    {m : ℕ} {t : Finset ℕ} {f : Profile} {s : Speed R h τ k}

def single (N : Net H) (Ω : H) (s : Speed R h τ k) (f : Profile) (m i : ℕ) :=
  chargeAt Ω (oppositeCut N (background s m))
    (oppositeCut N (background s m + copy R h τ k f i)) (probe N s m)

theorem bounded_background (s : Speed R h τ k) (m : ℕ) :
    ∃ C, ∀ x, |background s m x| ≤ C := (s.rails (long_straight m)).bounded_g

theorem bounded_raised (s : Speed R h τ k) (m i : ℕ) (hd : Direction f) :
    ∃ C, ∀ x, |raised s m i f x| ≤ C := by
  obtain ⟨a,ha⟩ := bounded_background s m
  obtain ⟨b,hb⟩ := hd.abs_le
  exact ⟨b+a, fun x => (abs_add_le _ _).trans
    (add_le_add (hb (x-mark R h τ k i)) (ha x))⟩

theorem dual_background {S : System H} (D : CutData S) (s : Speed R h τ k) (m : ℕ) :
    (S.net.cut (background s m)).commutant = oppositeCut S.net (background s m) := by
  obtain ⟨_,ha⟩ := bounded_background s m
  exact D.dual (s.continuous_upperProfile _) (Subquadratic.of_bounded ha)

theorem dual_raised {S : System H} (D : CutData S) (s : Speed R h τ k)
    (m i : ℕ) (hd : Direction f) :
    (S.net.cut (raised s m i f)).commutant =
      oppositeCut S.net (background s m + copy R h τ k f i) := by
  obtain ⟨_,ha⟩ := bounded_raised s m i hd
  have hc : Continuous (raised s m i f) :=
    (hd.continuous.comp (continuous_id.sub continuous_const)).add (s.continuous_upperProfile _)
  rw [D.dual hc (Subquadratic.of_bounded ha), raised, add_comm]
  rfl

namespace Layout

variable (l : Layout s f m t)
include l

theorem one_le {i : ℕ} (hi : i ∈ t) : copy R h τ k f i ≤ packet R h τ k f t := by
  intro x
  rw [packet, Finset.sum_apply]
  exact Finset.single_le_sum (fun j _ => l.direction.nonneg (x - mark R h τ k j)) hi

theorem directions (i : ℕ) : Direction (copy R h τ k f i) := by
  obtain ⟨a,ha⟩ := l.direction.bounded
  exact ⟨fun x => l.direction.nonneg (x - mark R h τ k i),
    l.direction.continuous.comp (continuous_id.sub continuous_const),
    a, fun x => ha (x - mark R h τ k i)⟩

variable [TopologicalSpace.SeparableSpace H] (K : Kinematics G) (D : CutData K.system)
    (r : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (hr : Read G.net G.vacuum s m)

include K D r v hr in
theorem sum_le : ∑ i ∈ t, single G.net G.vacuum s f m i ≤ l.fee G.net G.vacuum :=
  outward_sum K v (MixedCut.of_cutData D v.unit) t (copy R h τ k f)
    (fun i _ => l.directions i) (bounded_background s m)
    (l.probe_apart r v) (Cut.approximable hr v)

include K D r v hr in
theorem select (hg : Gluing G.net R h τ k) (ht : t.Nonempty)
    (hδ : 0 ≤ δ) (hc : (l.fee G.net G.vacuum).toReal ≤ t.card * δ) :
    ∃ p : Trial K.system s f, p.m = m ∧ p.charge ≤ ENNReal.ofReal δ := by
  obtain ⟨i,hi,he⟩ := exists_small ht (l.finite r v hr) (l.sum_le K D r v hr) hδ hc
  have ha : Apart (K.system.net.cut (raised s m i f)).commutant (probe G.net s m) := by
    rw [dual_raised D s m i l.direction]
    exact (l.probe_apart r v).mono
      (oppositeCut_mono _ (add_le_add_right (l.one_le hi) _)) le_rfl
  have hid : (join (K.system.net.cut (background s m)).commutant (probe G.net s m)).commutant =
      wholeTube G.net R h τ k (first m) := by
    rw [dual_background D]
    exact Cut.identifies hr
  let p : Trial K.system s f :=
    ⟨m,l.positive,i,l.middle i hi,hg,probe G.net s m,Cut.approximable hr v,ha,hid⟩
  refine ⟨p,rfl,?_⟩
  change chargeAt G.vacuum (K.system.net.cut (background s m)).commutant
    (K.system.net.cut (raised s m i f)).commutant (probe G.net s m) ≤ _
  rw [dual_background D, dual_raised D s m i l.direction]
  exact he

end Layout
end UniqueCFT.Modular.Table.Tile
end
