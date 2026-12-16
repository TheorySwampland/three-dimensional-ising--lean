module

public import UniqueCFT.Entropy.Pulse.Adjacent
public import UniqueCFT.Entropy.Pulse.Cuts
public import UniqueCFT.Entropy.Pulse.Net

/-! A physical pulse table on an open spacetime net. The three gluing
relations are the two semicircle seams and the common swept tube at its
two cuts. Every separation follows from open-set locality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ}

/-- The same representation implements the exact final motion of
each word on all the local algebras at the next cut. -/
structure Frames (N : Net H) (Ω : H) (h τ k : ℝ) where
  op : Path → Motion H
  fixes : ∀ w, op w Ω = Ω
  image : ∀ w U, IsOpen U → conjugate (op w) (N.alg U) = N.alg (transport h τ k w '' U)

/-- Equalities of generated algebras at the three geometrical seams.
These do not refer to any of the information readings. -/
structure Gluing (N : Net H) (R h τ k : ℝ) : Prop where
  right : ∀ q r, N.alg (pathArm R h τ k true (q ++ r)) =
    join (N.alg (pathArm R h τ k true q))
      (N.alg (transport h τ k q '' pathArm R h τ k true r))
  left : ∀ p q, N.alg (transport h τ k q '' pathArm R h τ k false (p ++ q)) =
    join (N.alg (transport h τ k q '' pathArm R h τ k false q))
      (N.alg (pathArm R h τ k false p))
  tube : ∀ q, join (N.alg (disk R)) (N.alg (pathArm R h τ k true q)) =
    join (N.alg (transport h τ k q '' disk R))
      (N.alg (transport h τ k q '' pathArm R h τ k false q))

/-- Actual conditional information on the geometry of arbitrary words. -/
def full (N : Net H) (Ω : H) (R h τ k : ℝ) (p q : Path) : ℝ≥0∞ :=
  (spatialGain Ω).info (N.alg (pathArm R h τ k false p)) (N.alg (disk R))
    (N.alg (pathArm R h τ k true q))

theorem Gluing.cuts (hg : Gluing N R h τ k) (u : Frames N Ω h τ k)
    (hl : Local N.alg) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4)
    (hd : (spatialGain Ω).test (N.alg (disk R)))
    (ht : ∀ i w, (spatialGain Ω).test (N.alg (pathArm R h τ k i w))) :
    Cuts Ω (fun p => N.alg (pathArm R h τ k false p)) (N.alg (disk R))
      (fun q => N.alg (pathArm R h τ k true q)) u.op where
  fixes := u.fixes
  right_join q r := by rw [u.image _ _ (isOpen_pathArm _ _ _ _ _ _), hg.right]
  left_join p q := by
    rw [u.image _ _ (isOpen_pathArm _ _ _ _ _ _), u.image _ _ (isOpen_pathArm _ _ _ _ _ _),
      hg.left]
  tube q := by
    rw [conjugate_join, u.image _ _ (isOpen_disk _), u.image _ _ (isOpen_pathArm _ _ _ _ _ _),
      hg.tube]
  test_left := ht false
  test_right := ht true
  test_disk := hd
  ld p := Apart.symm (hl _ _ (isOpen_pathArm _ _ _ _ _ _) (isOpen_disk _)
    (fun _ hp _ hy => spacelike_disk hp hy))
  dr q := hl _ _ (isOpen_pathArm _ _ _ _ _ _) (isOpen_disk _)
    (fun _ hp _ hy => spacelike_disk hp hy)
  lr p q := hl _ _ (isOpen_pathArm _ _ _ _ _ _) (isOpen_pathArm _ _ _ _ _ _)
    (fun _ hp _ hy => spacelike_arms hp hy)
  ll p q := by
    rw [u.image _ _ (isOpen_pathArm _ _ _ _ _ _)]
    apply Apart.symm
    exact hl _ _ (isOpen_pathArm _ _ _ _ _ _) (transport_open _ _ _ _ (isOpen_pathArm _ _ _ _ _ _))
      (fun _ hp _ hy => adjacent_left hh hτ hτ' hp hy)
  rr q r := by
    rw [u.image _ _ (isOpen_pathArm _ _ _ _ _ _)]
    exact hl _ _ (transport_open _ _ _ _ (isOpen_pathArm _ _ _ _ _ _)) (isOpen_pathArm _ _ _ _ _ _)
      (fun _ hp _ hy => adjacent_right hh hτ hτ' hy hp)
  nil_left := by rw [pathArm_nil]; exact N.mono (Set.empty_subset _)
  nil_right := by rw [pathArm_nil]; exact N.mono (Set.empty_subset _)

theorem Gluing.realizes (hg : Gluing N R h τ k) (u : Frames N Ω h τ k) (v : Vacuum Ω)
    (hl : Local N.alg) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4)
    (hd : (spatialGain Ω).test (N.alg (disk R)))
    (ht : ∀ i w, (spatialGain Ω).test (N.alg (pathArm R h τ k i w))) :
    (spatialGain Ω).cut.Realizes (full N Ω R h τ k) :=
  (hg.cuts u hl hh hτ hτ' hd ht).realizes v

end UniqueCFT.Entropy.Pulse
end
