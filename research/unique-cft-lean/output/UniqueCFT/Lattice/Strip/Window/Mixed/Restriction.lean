module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Keep
public import UniqueCFT.Lattice.Strip.Window.Mixed.Commutation
public import UniqueCFT.Lattice.Strip.Window.Mixed.Witness
public import UniqueCFT.Lattice.Strip.Window.Keep.Actual
public import UniqueCFT.Lattice.Strip.Window.Density.Approximation

/-! Enlarge the finite supports for the comparison words, keeping
the original test algebra. The smaller chart retains the measured
labels while both charts use the same outside spin observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Kosaki Mutual Planar QFTModel.Ising3D
open Coupling (globalGerm)

set_option synthInstance.maxSize 1024

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {P Q : ℕ → Pair} {S T L R : ℕ → Type*}
    [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]
    (e : ∀ n, Pattern (P n).first ≃ S n × L n) (f : ∀ n, Pattern (P n).second ≃ T n × R n)
    {W Y : Set ℂ} {u v i j : Planar.Patch}

theorem comparison_transport (b : ∀ n, Buffer (Q n))
    (hV : Germ.Exhausts a (fun n => (b n).volume))
    (ha : ∀ n, (P n).first ⊆ (Q n).first)
    (hb : ∀ n, (P n).second ⊆ (Q n).second)
    {Z : Set (Germ.Plane μ →L[ℝ] Germ.Plane μ)}
    (h : ExteriorWordsOn (Germ.actual r (Germ.smallBuffer b ha hb) hV).compare Z
      (fun n X => readPair (e n) (f n) X = X)) :
    ExteriorWordsOn (Germ.actual r b hV).compare Z (tests e f ha hb) := by
  refine h.transport (fun n => Keep.relabel (b n) (ha n) (hb n) ν)
    (Germ.compare_smaller r b hV ha hb) ?_
  rintro n _ ⟨X,hX,rfl⟩
  exact ⟨X,hX,Keep.relabel_act (b n) (ha n) (hb n) ν X⟩

set_option maxHeartbeats 800000 in
theorem outer_of_checks
    (hu : u.core ⊆ W) (hv : v.core ⊆ Y)
    (hw : closure W ⊆ u.window) (hy : closure Y ⊆ v.window)
    (hi : closure u.window ⊆ i.core) (hj : closure v.window ⊆ j.core)
    (hd : Disjoint (closure i.window) (closure j.window))
    {V : ℕ → Finset PlaneSite}
    (hvol : ∀ n, i.windowSites r.limit.1 n ∪ j.windowSites r.limit.1 n ⊆ V n)
    (hV : Germ.Exhausts a V)
    (ha : ∀ n, (P n).first ⊆ (Buffer.pair r.limit.1 i j hd n).first)
    (hb : ∀ n, (P n).second ⊆ (Buffer.pair r.limit.1 i j hd n).second)
    (he : let b := Buffer.patches r.limit.1 i j hd V hvol
      ExteriorWordsOn (Germ.actual r (Germ.smallBuffer b ha hb) hV).compare
        (checks r W Y u.core v.core) (fun n X => readPair (e n) (f n) X = X)) :
    let D := Records.ofRealization r
    RecordOuterTrials e f (fun n => (P n).restricted ν (V n)) (vacuum globalGerm μ.toMeasure)
      (D.mixed u.core u.window) (D.mixed v.core v.window) := by
  let L := Density.apparatus r i j hd hvol hV
  let := L.separable
  have hdens := Density.approximation r i j hd hvol hV
  have hx := comparison_transport r e f (Buffer.patches r.limit.1 i j hd V hvol) hV ha hb he
  apply outer_restrict e f ha hb (fun n => (L.buffer n).contain)
  apply OuterTrialsOn.of_commutant L.trace L.coupled.coupling.contractive
    L.coupled.coupling.asymptotic_inner L.strong_vacuum hdens hx
  intro x h
  exact mixed_words r hi hj hd hvol hV hdens (checks_centralizer r hu hv hw hy h)

end UniqueCFT.StripWindow.Mixed
end
