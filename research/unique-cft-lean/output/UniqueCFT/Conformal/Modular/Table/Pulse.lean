module

public import UniqueCFT.Conformal.Modular.Table.Body
public import UniqueCFT.Conformal.Modular.Table.Physical
public import UniqueCFT.Entropy.Pulse.Transport
import Mathlib.Tactic.Positivity

/-! From a marked perturbation of the physical long block to a
four-corner approximation of the cut tube. The charge is read in
the original frame and the limiting cut in the marked rest frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Geometry.RayCut Entropy.Pulse Entropy.PulseWord.Algebra Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {R h τ k : ℝ} {f : Profile}

def background (s : Speed R h τ k) (m : ℕ) := s.upperProfile (long m)

def raised (s : Speed R h τ k) (m i : ℕ) (f : Profile) :=
  offsetProfile (mark R h τ k i) f + background s m

/-- A single marked experiment on the original cut, before any frame
change or limiting operation. -/
structure Trial (S : System H) (s : Speed R h τ k) (f : Profile) where
  m : ℕ
  count : 0 < m
  i : ℕ
  mark : Middle m i
  glue : Gluing S.net R h τ k
  probe : VonNeumannAlgebra H
  approximable : Approximable probe
  apart : Apart (S.net.cut (raised s m i f)).commutant probe
  identifies : (join (S.net.cut (background s m)).commutant probe).commutant =
    wholeTube S.net R h τ k (first m)

namespace Trial

variable {s : Speed R h τ k} (p : Trial S s f)

def charge := chargeAt S.modular.vacuum (S.net.cut (background s p.m)).commutant
  (S.net.cut (raised s p.m p.i f)).commutant p.probe

def moved := conjugate (centerOp S R h τ k p.i) p.probe

theorem moved_approximable : Approximable p.moved := by
  obtain ⟨_,hm⟩ := p.approximable
  exact ⟨_, hm.conjugate _⟩

theorem moved_apart :
    Apart (S.net.cut (f + rest s (long p.m) (p.i*h))).commutant p.moved := by
  rw [← center_raised s S p.mark.le]
  exact p.apart.conjugate _

theorem moved_identifies (V : RailMotion S.net S.modular.vacuum R) :
    (join (S.net.cut (rest s (long p.m) (p.i*h))).commutant p.moved).commutant =
      S.net.alg (runDomain R h τ k p.m p.i) := by
  rw [← center_cut s S p.mark.le, moved, ← conjugate_join, conjugate_commutant]
  exact (congrArg (conjugate (centerOp S R h τ k p.i)) p.identifies).trans
    (center_first s p.glue V p.m p.i)

theorem moved_charge (hΩ : ‖S.modular.vacuum‖ = 1) :
    chargeAt S.modular.vacuum (S.net.cut (rest s (long p.m) (p.i*h))).commutant
      (S.net.cut (f + rest s (long p.m) (p.i*h))).commutant p.moved = p.charge := by
  rw [← center_raised s S p.mark.le, ← center_cut s S p.mark.le, moved]
  exact chargeAt_fixed _ hΩ (center_fixes _ _ _ _ _ _) _ _ _

end Trial

theorem pulseSpeed (r : Geometry.RayCut.Schedule R) (n : ℕ) :
    Speed R (r.h n) (r.τ n) (r.k n) :=
  ⟨r.radius, r.step n, r.shoulder n, r.short n, r.subluminal n⟩

/-- The selected pulse runs may depend on the entire perturbation. -/
structure Marked (S : System H) (R : ℝ) (f : Profile) where
  schedule : Geometry.RayCut.Schedule R
  trial : ∀ n, Trial S (pulseSpeed schedule n) f
  grow : Tendsto (fun n => (trial n).m * schedule.h n) atTop atTop
  gain : Tendsto (fun n => (trial n).charge) atTop (𝓝 0)

def Marked.physical (p : Marked S R f) (V : RailMotion S.net S.modular.vacuum R)
    (hΩ : ‖S.modular.vacuum‖ = 1) : Physical S R f where
  background n := rest (pulseSpeed p.schedule n) (long (p.trial n).m)
    ((p.trial n).i * p.schedule.h n)
  continuous _ := continuous_rest _ _ _
  growth n := rest_subquadratic _ (long_straight (p.trial n).m) _
  C := R⁻¹ * 13 ^ 2
  positive := by have hR := p.schedule.radius; positivity
  lower n := long_lower _ (p.schedule.speed n).le (p.trial n).mark
  upper _ := rest_upper _ _ _
  probe n := (p.trial n).moved
  approximable n := (p.trial n).moved_approximable
  apart n := (p.trial n).moved_apart
  domain n := runDomain R (p.schedule.h n) (p.schedule.τ n) (p.schedule.k n)
    (p.trial n).m (p.trial n).i
  disk n := runDomain_disk (p.trial n).mark.le
  identifies n := (p.trial n).moved_identifies V
  covers := runDomain_covers p.schedule (fun n => (p.trial n).mark) p.grow
  enclosure := p.schedule.enclosure (Eventually.of_forall fun n =>
    runDomain_screened (pulseSpeed p.schedule n) (p.trial n).count)
  charge := p.gain.congr' (Eventually.of_forall fun n => ((p.trial n).moved_charge hΩ).symm)

end UniqueCFT.Modular.Table
end
