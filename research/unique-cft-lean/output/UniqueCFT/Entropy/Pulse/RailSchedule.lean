module

public import UniqueCFT.Entropy.Pulse.RailGuard
public import UniqueCFT.Entropy.Pulse.Guarded
public import UniqueCFT.Entropy.Pulse.Exterior
public import UniqueCFT.Entropy.Pulse.Mount
public import UniqueCFT.Entropy.Pulse.CostScale
public import UniqueCFT.Entropy.Pulse.RowFamily

/-!
# The signed schedule on the spacetime net

The charge is defined on all guarded profiles, with the concrete
wedges and the concrete planar tails. The local comparison family may
have an arbitrary parameterization. Its upper, lower and tail tests
come from the compact tests on the original profiles.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k L : ℝ} {s : Speed R h τ k} {u : Frames N Ω h τ k}

structure RailSchedule (N : Net H) (Ω : H) (R : ℝ) : Prop where
  local_net : Local N.alg
  cyclic : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω
  tests : ∀ L, RailTests N (2*R) L
  windows : ∀ L, RailWindows Ω ((tests L).data local_net)
    (fun n => N.alg (remote (2*R) n))

namespace RailSchedule

variable (d : RailSchedule N Ω R)

include d in
theorem seam (s : Speed R h τ k) (hg : Gluing N R h τ k) (u : Frames N Ω h τ k)
    (hd : Nonempty (CompactTests N (disk R)))
    (ha : ∀ i w, Nonempty (CompactTests N (pathArm R h τ k i w)))
    (he : ∀ i w, (pathArm R h τ k i w).Nonempty →
      ∃ T, Apart T (N.alg (pathArm R h τ k i w)) ∧
        join T (N.alg (pathArm R h τ k i w)) = (N.alg (disk R)).commutant) :
    DiskSeam u R :=
  ⟨s.cuts_of_tests d.local_net d.cyclic hd ha hg u,
    d.cyclic _ (isOpen_disk _) (disk_nonempty s.radius),
    fun _ _ => d.cyclic _ (isOpen_pathArm _ _ _ _ _ _), he⟩

variable [TopologicalSpace.SeparableSpace H]

def scale (d : RailSchedule N Ω R) (v : Vacuum Ω) (s : Speed R h τ k) :
    Normalization Ω s (fun _ => Rails.Guarded) :=
  Normalization.guarded s (fun L => (d.windows L).family v)

theorem outer (d : RailSchedule N Ω R) (v : Vacuum Ω) (s : Speed R h τ k)
    (i : Rails.GuardedPair (2*R) L) :
    ((d.scale v s).family L).outer i = exterior N i.val := rfl

theorem outer_eq (d : RailSchedule N Ω R) (v : Vacuum Ω) (s : Speed R h τ k)
    {w : Path} (hw : Path.Straight w)
    (he : (wholeTube N R h τ k w).commutant = exterior N (s.rails hw))
    (i : Rails.GuardedPair (2*R) L) (hl : duration h w = L)
    (hg : i.val.g = s.upperProfile w) (hk : i.val.k = s.lowerProfile w) :
    (wholeTube N R h τ k w).commutant = ((d.scale v s).family L).outer i := by
  subst L
  rw [d.outer, he]
  simp only [exterior, Rails.upper, Rails.lower, Speed.rails, hg, hk]

variable {ι : Type*} [Preorder ι]

/-- The two tails are fixed, but the admissible changes to the rails
may depend on the disks and both outside arms. -/
theorem rejoins (d : RailSchedule N Ω R) (v : Vacuum Ω) (s : Speed R h τ k)
    (a : Station Ω) (f : ι → Rails.GuardedPair (2*R) L) (hf : Monotone f)
    (hc : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) (i₀ : ι)
    (ha : ∀ i, ∃ A, Apart A a.both ∧ a.start ≤ A ∧ a.finish ≤ A ∧
      cap A a.both = exterior N (f i).val) :
    a.Rejoins (((d.scale v s).family L).pull f hf hc) where
  start := by
    obtain ⟨A,hA,hD,_,_⟩ := ha i₀
    exact hA.mono hD le_rfl
  cover := ha
  upper i := (d.tests L).upper_test d.local_net d.cyclic (f i)
  lower i := (d.tests L).lower_test d.local_net d.cyclic (f i)
  tails := (d.tests L).tails_test d.local_net d.cyclic (f i₀)

end RailSchedule
end UniqueCFT.Entropy.Pulse
end
