module

public import UniqueCFT.Entropy.Pulse.Segment
public import UniqueCFT.Entropy.Pulse.Station
public import UniqueCFT.Entropy.Pulse.Reading

/-!
# Fixing both disk frames

An arm may be empty, in which case local generation and the cut
test already make its algebra a matrix factor. Rejoining the disk
exterior is needed only when the arm is nonempty.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A D : VonNeumannAlgebra H}

theorem Removable.conjugate (h : Removable Ω D A) (m : Motion H) (hm : m Ω = Ω) :
    Removable Ω (Geometry.Wedge.conjugate m D) (Geometry.Wedge.conjugate m A) := by
  rcases h with h | ⟨hd,ha,T,ht,he⟩
  · exact .inl (h.conjugate m)
  refine .inr ⟨by simpa only [hm] using hd.conjugate m,
    by simpa only [hm] using ha.conjugate m, _, ht.conjugate m, ?_⟩
  rw [← conjugate_join, he, conjugate_commutant]

end UniqueCFT.Entropy.PulseWord.Algebra
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ} {u : Frames N Ω h τ k}

/-- The tests, cyclicity and disk aperture needed for a fixed placement. -/
structure DiskSeam (u : Frames N Ω h τ k) (R : ℝ) : Prop where
  cuts : Cuts Ω (fun p => N.alg (pathArm R h τ k false p)) (N.alg (disk R))
    (fun q => N.alg (pathArm R h τ k true q)) u.op
  disk : Cyclic (N.alg (Geometry.Pulse.disk R)) Ω
  cyclic : ∀ i w, (pathArm R h τ k i w).Nonempty → Cyclic (N.alg (pathArm R h τ k i w)) Ω
  rejoin : ∀ i w, (pathArm R h τ k i w).Nonempty →
    ∃ T, Apart T (N.alg (pathArm R h τ k i w)) ∧
      join T (N.alg (pathArm R h τ k i w)) = (N.alg (Geometry.Pulse.disk R)).commutant

namespace DiskSeam

variable (d : DiskSeam u R) (V : RailMotion N Ω R)

include d in
theorem removable (i : Bool) (w : Path) :
    Removable Ω (N.alg (Geometry.Pulse.disk R)) (N.alg (pathArm R h τ k i w)) := by
  rcases (pathArm R h τ k i w).eq_empty_or_nonempty with he | hn
  · have ht : (spatialGain Ω).test (N.alg (pathArm R h τ k i w)) := by
      cases i
      · exact d.cuts.test_left w
      · exact d.cuts.test_right w
    rw [he] at ht ⊢
    obtain ⟨S,hs⟩ := spatial_approximable ht
    have ha : N.alg ∅ = S 0 := le_antisymm
      (N.generate ∅ _ isOpen_empty fun _ hp => False.elim hp) (hs.subset _)
    exact .inl (ha.symm ▸ hs.factor 0)
  · exact .inr ⟨d.disk, d.cyclic i w hn, d.rejoin i w hn⟩

theorem fixes (V : RailMotion N Ω R) (u : Frames N Ω h τ k) (l : Path) :
    (V.op * u.op l) Ω = Ω := by
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, u.fixes, V.fixes]

def station (d : DiskSeam u R) (V : RailMotion N Ω R) (l p r : Path) : Station Ω where
  left := placed N R h τ k l (pathArm R h τ k false l)
  right := placed N R h τ k l (transport h τ k p '' pathArm R h τ k true r)
  start := placed N R h τ k l (Geometry.Pulse.disk R)
  finish := placed N R h τ k l (transport h τ k p '' Geometry.Pulse.disk R)
  arms := by
    rw [V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _),
      V.placed_move_eq u _ _ (isOpen_pathArm _ _ _ _ _ _)]
    have e : conjugate (u.op p) (N.alg (pathArm R h τ k true r)) ≤
        N.alg (pathArm R h τ k true (p++r)) := by
      rw [d.cuts.right_join]; exact le_join_right _ _
    exact ((d.cuts.lr l (p++r)).mono le_rfl e).conjugate _
  left_test := by
    rw [V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _)]
    simpa only [fixes V u l] using spatial_test_conjugate (V.op * u.op l) (d.cuts.test_left l)
  right_test := by
    rw [V.placed_move_eq u _ _ (isOpen_pathArm _ _ _ _ _ _)]
    simpa only [fixes V u l] using spatial_test_conjugate (V.op * u.op l)
      (d.cuts.test_move p (d.cuts.test_right r))
  initial := by
    rw [V.placed_eq u _ (isOpen_disk _)]
    simpa only [fixes V u l] using d.disk.conjugate (V.op * u.op l)
  first := by
    rw [V.placed_eq u _ (isOpen_disk _), V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _)]
    exact (d.removable false l).conjugate _ (fixes V u l)
  last := by
    rw [V.placed_move_eq u _ _ (isOpen_disk _), V.placed_move_eq u _ _ (isOpen_pathArm _ _ _ _ _ _)]
    exact ((d.removable true r).conjugate _ (u.fixes p)).conjugate _ (fixes V u l)

end DiskSeam
end UniqueCFT.Entropy.Pulse
end
