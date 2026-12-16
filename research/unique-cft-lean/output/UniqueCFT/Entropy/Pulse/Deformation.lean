module

public import UniqueCFT.Entropy.Pulse.RailSchedule
public import UniqueCFT.Entropy.Pulse.Align

/-!
# Deforming the marked part of a path

A family fixes the unmarked arms and two disks. Its parameter order
is the inclusion order on the two exterior wedges. The actual words
only enter through the two endpoint profiles. Intermediate profiles
need not come from words.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k : ℝ} {s : Speed R h τ k} {u : Frames N Ω h τ k}
    {l p q r : Path} {ι : Type} [Preorder ι]

structure Deformation (c : DiskSeam u R) (V : RailMotion N Ω R)
    (s : Speed R h τ k) (l p q r : Path) (ι : Type) [Preorder ι] where
  rails : ι → Rails.GuardedPair (2*R) (duration h (l++p++r))
  mono : Monotone rails
  common : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j
  first : ι
  last : ι
  initial_upper : (rails first).val.g = s.upperProfile (l++p++r)
  initial_lower : (rails first).val.k = s.lowerProfile (l++p++r)
  final_upper : (rails last).val.g = s.upperProfile (l++q++r)
  final_lower : (rails last).val.k = s.lowerProfile (l++q++r)
  rejoin : ∀ i,
    let a := c.station V l p r
    ∃ A, Apart A a.both ∧ a.start ≤ A ∧ a.finish ≤ A ∧ cap A a.both = exterior N (rails i).val

/-- The tube exterior theorem at the two endpoints is the only
whole-word duality used in the loss identity. -/
def TubeDuality (N : Net H) (s : Speed R h τ k) : Prop :=
  ∀ {w : Path} (hw : Path.Straight w),
    (wholeTube N R h τ k w).commutant = exterior N (s.rails hw)

variable [TopologicalSpace.SeparableSpace H]
    {c : DiskSeam u R} {V : RailMotion N Ω R}

namespace Deformation

variable (x : Deformation c V s l p q r ι) (d : RailSchedule N Ω R) (v : Vacuum Ω)

def family : RailFamily Ω ι :=
  ((d.scale v s).family _).pull x.rails x.mono x.common

theorem rejoins : (c.station V l p r).Rejoins (x.family d v) :=
  d.rejoins v s _ x.rails x.mono x.common x.first x.rejoin

def placement : Placement (x.family d v) := (x.rejoins d v).placement v

theorem insertion (hr : (spatialGain Ω).Represents Ω) (hg : Gluing N R h τ k)
    (hf : ∀ a b, full N Ω R h τ k a b ≠ ⊤) (hd : TubeDuality N s)
    (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r)) :
    Insertion (x.placement d v) (fun w => N.alg (pathArm R h τ k false w))
      (N.alg (disk R)) (fun w => N.alg (pathArm R h τ k true w))
      u.op (d.scale v s).signed l p q r x.first x.last := by
  have eq := Path.endpoint_wrap he l r
  have hw' : Path.Straight (l++q++r) := by
    obtain ⟨n,hn⟩ := hw
    exact ⟨n,eq.symm.trans hn⟩
  have hl : duration h (l++q++r) = duration h (l++p++r) := by rw [duration, ← eq]; rfl
  refine (d.scale v s).insertion v x.rails x.mono x.common he hw rfl
    x.initial_upper x.initial_lower x.final_upper x.final_lower ⟨V.op * u.op l, ?_, ?_⟩
  · exact c.located V v hr hg hf (x.rejoins d v) rfl
      (d.outer_eq v s hw (hd hw) _ rfl x.initial_upper x.initial_lower)
  · exact c.located V v hr hg hf (x.rejoins d v) (c.station_eq V he l r)
      (d.outer_eq v s hw' (hd hw') _ hl x.final_upper x.final_lower)

end Deformation

def Synchronized (c : DiskSeam u R) (V : RailMotion N Ω R) (s : Speed R h τ k)
    (d : RailSchedule N Ω R) (v : Vacuum Ω) : Prop :=
  ∀ {p q : Path}, Path.endpoint p = Path.endpoint q → ∀ l r l' r' : Path,
    Path.Straight (l++p++r) → Path.Straight (l'++p++r') →
    ∃ (A B : Type) (_ : Preorder A) (_ : Preorder B)
      (x : Deformation c V s l p q r A) (y : Deformation c V s l' p q r' B),
      LocalAlterations (x.placement d v) (y.placement d v) (x.first, y.first) (x.last, y.last)

variable {d : RailSchedule N Ω R} {v : Vacuum Ω}

theorem Synchronized.insertions (x : Synchronized c V s d v)
    (hr : (spatialGain Ω).Represents Ω) (hg : Gluing N R h τ k)
    (hf : ∀ a b, full N Ω R h τ k a b ≠ ⊤) (hd : TubeDuality N s) :
    u.Insertions R (d.scale v s).signed := by
  intro p q he l r l' r' hw hw'
  obtain ⟨A,B,ha,hb,a,b,h⟩ := x he l r l' r' hw hw'
  exact ⟨A,B,ha,hb,a.family d v,b.family d v,a.placement d v,b.placement d v,
    (a.first,b.first),(a.last,b.last),a.insertion d v hr hg hf hd he hw,
    b.insertion d v hr hg hf hd he hw',h⟩

end UniqueCFT.Entropy.Pulse
end
