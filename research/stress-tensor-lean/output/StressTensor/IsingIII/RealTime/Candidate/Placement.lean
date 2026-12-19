module

public import StressTensor.IsingIII.RealTime.Candidate.Boundary
public import StressTensor.IsingIII.RealTime.Candidate.Continuation
import Mathlib.Tactic.Abel

/-! From absolute Wightman coordinates to a tensor at the origin.
The scalar labels are reversed when the adjacent differences are read
backwards from the final tensor insertion. A common imaginary translation
puts the first point in the forward cone. The kernel is independent of
this translation even at order zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Candidate

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology ComplexConjugate

open UniqueCFT.Tube (cbasis isOpen_tube)

variable {n : ℕ}

def prepend (z : ComplexConfig 2 n) : ComplexConfig 2 (n+1) := Fin.cons 0 z

def step (z : ComplexConfig 2 n) (k : Fin n) : Event :=
  z k - prepend z k.castSucc

theorem mem_iff_step (z : ComplexConfig 2 n) :
    z ∈ forwardTube 2 n ↔ ∀ k, (fun i => (step z k i).im) ∈ openFutureCone 2 := by
  change ForwardDirection (fun k i => (z k i).im) ↔ _
  unfold ForwardDirection
  refine forall_congr' fun k => ?_
  let p : Fin n := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
  have hp : (fun i => (prepend z k.castSucc i).im) =
      if k.val = 0 then (0 : Point 2) else (fun i => (z p i).im) := by
    by_cases hk : k.val = 0
    · have he : k.castSucc = 0 := Fin.ext hk
      simp [he, prepend, hk]
      rfl
    · have he : k.castSucc = p.succ := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_succ, p]
        omega
      simp [he, prepend, hk]
  change ((fun i => (z k i).im) - (if k.val = 0 then (0 : Point 2)
    else (fun i => (z p i).im))) ∈ openFutureCone 2 ↔ _
  rw [← hp]
  change (fun i => (z k i).im - (prepend z k.castSucc i).im) ∈ openFutureCone 2 ↔ _
  simp only [step, Pi.sub_apply, Complex.sub_im]

/-- The last event carries the tensor. Earlier events carry the scalars
in reverse label order, displaced from the tensor by minus the given
relative coordinate. -/
def place (z : ComplexConfig 2 n) (a : Event) : ComplexConfig 2 (n+1) :=
  fun k => a - prepend z k.rev

theorem place_last (z : ComplexConfig 2 n) (a : Event) : place z a (Fin.last n) = a := by
  simp [place, prepend]

theorem place_cast (z : ComplexConfig 2 n) (a : Event) (k : Fin n) :
    place z a k.castSucc = a - z k.rev := by
  simp only [place, Fin.rev_castSucc, prepend, Fin.cons_succ]

theorem step_place (z : ComplexConfig 2 n) (a : Event) (k : Fin n) :
    step (place z a) k.succ = step z k.rev := by
  simp only [step, prepend, place, Fin.castSucc_succ, Fin.cons_succ,
    Fin.rev_succ, Fin.rev_castSucc]
  abel

theorem mem_place_iff (z : ComplexConfig 2 n) (a : Event) :
    place z a ∈ forwardTube 2 (n+1) ↔
      (fun i => (a i - prepend z (Fin.last n) i).im) ∈ openFutureCone 2 ∧
      z ∈ forwardTube 2 n := by
  rw [mem_iff_step, mem_iff_step]
  have h₀ : step (place z a) 0 = a - prepend z (Fin.last n) := by
    simp [step, place, prepend]
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · simpa only [h₀, Pi.sub_apply] using h 0
    simpa only [step_place, Fin.rev_rev] using h k.rev.succ
  · rintro ⟨ha,hz⟩ k
    cases k using Fin.cases with
    | zero => simpa only [h₀, Pi.sub_apply] using ha
    | succ k => rw [step_place]; exact hz k.rev

/-- This common shift chooses the first point at imaginary time one.
The definition also applies to the vacuum with no scalar slots. -/
def anchor (z : ComplexConfig 2 n) : Event :=
  ![Complex.I, 0, 0] + prepend z (Fin.last n)

def assemble (z : ComplexConfig 2 n) : ComplexConfig 2 (n+1) := place z (anchor z)

theorem assemble_mem {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    assemble z ∈ forwardTube 2 (n+1) := by
  refine (mem_place_iff _ _).mpr ⟨?_, hz⟩
  simp only [anchor, Pi.add_apply, add_sub_cancel_right]
  constructor
  · norm_num
  · norm_num [square, metric, mulVec_diagonal, dotProduct, Fin.sum_univ_succ]

theorem prepend_diff (k : Fin (n+1)) :
    Differentiable ℂ (fun z : ComplexConfig 2 n => prepend z k) := by
  cases k using Fin.cases with
  | zero => simp only [prepend, Fin.cons_zero]; exact differentiable_const _
  | succ k => simp only [prepend, Fin.cons_succ]; fun_prop

theorem assemble_diff (n : ℕ) : Differentiable ℂ (assemble (n := n)) := by
  have hd : Differentiable ℂ (anchor (n := n)) :=
    (differentiable_const (c := (![Complex.I, 0, 0] : Event))).add (prepend_diff (Fin.last n))
  exact differentiable_pi.mpr fun k => hd.sub (prepend_diff k.rev)

theorem move_place (z : ComplexConfig 2 n) (a c : Event) :
    move (place z a) (c - a) = place z c := by
  funext k
  change (a - prepend z k.rev) + (c - a) = c - prepend z k.rev
  abel

theorem act_place (L : Matrix (Fin 3) (Fin 3) ℂ) (z : ComplexConfig 2 n) (a : Event) :
    act L (place z a) = place (act L z) (L *ᵥ a) := by
  funext k
  cases k using Fin.lastCases with
  | last => rw [act, place_last, place_last]
  | cast k => rw [act, place_cast, place_cast, mulVec_sub]; rfl

theorem vary_place (z : ComplexConfig 2 n) (a : Event) (i : Fin 3) (t : ℂ) :
    place (z + t • velocity i) (a + t • (Pi.single i 1 : Event)) =
      place z a + t • cbasis (Fin.last n) i := by
  funext k
  cases k using Fin.lastCases with
  | last => simp [place_last, cbasis]
  | cast k =>
    simp only [place_cast, Pi.add_apply, Pi.smul_apply, velocity, cbasis, Pi.single_eq_of_ne
      (Fin.castSucc_ne_last k), smul_zero, add_zero]
    abel

/-- All scalar insertions followed by exactly one tensor insertion. -/
def reduceWord (W : Word (n+1)) : Word n := fun i j z => W i j (assemble z)

abbrev LastLaw (W : Word (n+1)) (w : Distribution (n+1)) : Prop :=
  BoundaryLaw W w (fun _ : Unit => Fin.last n)

variable {W : Word (n+1)} {w : Distribution (n+1)} {z : ComplexConfig 2 n}

theorem LastLaw.reduce_eq (h : LastLaw W w) (ht : Translates w) (hz : z ∈ forwardTube 2 n)
    {a : Event} (ha : place z a ∈ forwardTube 2 (n+1)) (i j : Fin 3) :
    reduceWord W i j z = W i j (place z a) := by
  have hm : move (assemble z) (a - anchor z) = place z a := move_place z _ _
  rw [reduceWord, ← hm]
  exact (h.shift ht (assemble_mem hz) _ (by rwa [hm]) i j).symm

theorem LastLaw.reduce_holo (h : LastLaw W w) (i j : Fin 3) :
    DifferentiableOn ℂ (reduceWord W i j) (forwardTube 2 n) :=
  (h.data i j).holo.comp (assemble_diff n).differentiableOn (fun _ hz => assemble_mem hz)

theorem along {F : ComplexConfig 2 n → ℂ} (h : DifferentiableOn ℂ F (forwardTube 2 n))
    (hz : z ∈ forwardTube 2 n) (v : ComplexConfig 2 n) :
    HasDerivAt (fun t : ℂ => F (z + t • v)) (fderiv ℂ F z v) 0 := by
  have hd : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add z
  have hu : z + (0 : ℂ) • v ∈ forwardTube 2 n := by simpa using hz
  have hx := (h.differentiableAt ((isOpen_tube n).mem_nhds hu)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [Function.comp_def, zero_smul, add_zero] using hx

theorem along_mem (hz : z ∈ forwardTube 2 n) (v : ComplexConfig 2 n) :
    ∀ᶠ t in 𝓝 (0 : ℂ), z + t • v ∈ forwardTube 2 n :=
  (show Continuous (fun t : ℂ => z + t • v) by fun_prop).continuousAt.preimage_mem_nhds
    ((isOpen_tube n).mem_nhds (by simpa using hz))

/-- The apparent variation of the common base point cancels by
translation invariance. Only the final insertion differentiates. -/
theorem LastLaw.reduce_derivative (h : LastLaw W w) (ht : Translates w)
    (hz : z ∈ forwardTube 2 n) (i j : Fin 3) :
    fderiv ℂ (reduceWord W i j) z (velocity i) =
      fderiv ℂ (W i j) (assemble z) (cbasis (Fin.last n) i) := by
  have he : (fun t : ℂ => reduceWord W i j (z + t • velocity i)) =ᶠ[𝓝 0]
      (fun t => W i j (assemble z + t • cbasis (Fin.last n) i)) := by
    filter_upwards [along_mem hz (velocity i),
      along_mem (assemble_mem hz) (cbasis (Fin.last n) i)] with t hv hu
    change place z (anchor z) + t • cbasis (Fin.last n) i ∈ _ at hu
    rw [← vary_place] at hu
    rw [h.reduce_eq ht hv hu, vary_place]
    rfl
  exact (along (h.reduce_holo i j) hz (velocity i)).deriv.symm.trans <|
    he.deriv_eq.trans (along (h.data i j).holo (assemble_mem hz) (cbasis (Fin.last n) i)).deriv

/-- Absolute joint Wightman boundary equations give the relative
holomorphic tensor law, with no energy estimate for this tensor. -/
theorem LastLaw.tube (h : LastLaw W w) (ht : Translates w) : TubeLaw (reduceWord W) where
  holo := h.reduce_holo
  symmetric _ hz := h.tube_symmetric (assemble_mem hz)
  trace _ hz := h.tube_trace (assemble_mem hz)
  divergence z hz j := by
    simp_rw [fun i => h.reduce_derivative ht hz i j]
    simpa only [Fintype.sum_unique] using h.tube_divergence (assemble_mem hz) j
  lorentz z hz L hL a c := by
    let Λ := properMatrix L hL
    have h₁ : act (liftMatrix L) z ∈ forwardTube 2 n := act_mem Λ hz
    have h₂ : act (liftMatrix L) (place z (anchor z)) ∈ forwardTube 2 (n+1) :=
      act_mem Λ (assemble_mem hz)
    rw [act_place] at h₂
    change W a c (assemble z) = _
    rw [h.tube_lorentz (assemble_mem hz) L hL a c]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [h.reduce_eq ht h₁ h₂, assemble, act_place]

/-- Physical absolute positions of the scalar letters on the Wick slice.
The final tensor is undisturbed at the chosen common anchor. -/
theorem place_wick (Y : Config 2 n) (a : Event) (k : Fin n) :
    place (wickRotate (-Y)) a k.castSucc = a + wickRotate Y k.rev := by
  rw [place_cast]
  funext i
  rw [Pi.sub_apply, Pi.add_apply, wick_entry, wick_entry, Pi.neg_apply, Pi.neg_apply,
    Complex.ofReal_neg, mul_neg, sub_neg_eq_add]

/-- It is enough to identify the unphased matrix element at any admissible
absolute placement for each configuration. Neither the shift nor the
rotation neighborhood has to be uniform over configurations. -/
theorem LastLaw.reading (h : LastLaw W w) (ht : Translates w)
    {F : Fin 3 → Fin 3 → Config 2 n → ℂ} {Y : Config 2 n}
    (hm : StrictMono (fun k => -(Y k 0))) {d : ℝ} (hd : 0 ≤ d) (hp : ∀ k, d < -(Y k 0))
    (he : ∀ U : Config 2 n, StrictMono (fun k => -(U k 0)) → (∀ k, d < -(U k 0)) →
      ∃ a, place (wickRotate (-U)) a ∈ forwardTube 2 (n+1) ∧
        ∀ i j, F i j U = W i j (place (wickRotate (-U)) a)) :
    ScalarAt (fun i j U => conj (phase i j) * F i j U) Y := by
  refine (h.tube ht).reading hm hd hp (F := F) ?_
  intro U hU hUd i j
  obtain ⟨a,ha,hf⟩ := he U hU hUd
  rw [hf i j, h.reduce_eq ht (wick_mem hU (fun k => hd.trans_lt (hUd k))) ha]

#check @StressTensor.IsingIII.RealTime.Candidate.prepend
#check @StressTensor.IsingIII.RealTime.Candidate.step
#check @StressTensor.IsingIII.RealTime.Candidate.mem_iff_step
#check @StressTensor.IsingIII.RealTime.Candidate.place
#check @StressTensor.IsingIII.RealTime.Candidate.place_last
#check @StressTensor.IsingIII.RealTime.Candidate.place_cast
#check @StressTensor.IsingIII.RealTime.Candidate.step_place
#check @StressTensor.IsingIII.RealTime.Candidate.mem_place_iff
#check @StressTensor.IsingIII.RealTime.Candidate.anchor
#check @StressTensor.IsingIII.RealTime.Candidate.assemble
#check @StressTensor.IsingIII.RealTime.Candidate.assemble_mem
#check @StressTensor.IsingIII.RealTime.Candidate.prepend_diff
#check @StressTensor.IsingIII.RealTime.Candidate.assemble_diff
#check @StressTensor.IsingIII.RealTime.Candidate.move_place
#check @StressTensor.IsingIII.RealTime.Candidate.act_place
#check @StressTensor.IsingIII.RealTime.Candidate.vary_place
#check @StressTensor.IsingIII.RealTime.Candidate.reduceWord
#check @StressTensor.IsingIII.RealTime.Candidate.LastLaw
#check @StressTensor.IsingIII.RealTime.Candidate.LastLaw.reduce_eq
#check @StressTensor.IsingIII.RealTime.Candidate.LastLaw.reduce_holo
#check @StressTensor.IsingIII.RealTime.Candidate.along
#check @StressTensor.IsingIII.RealTime.Candidate.along_mem
#check @StressTensor.IsingIII.RealTime.Candidate.LastLaw.reduce_derivative
#check @StressTensor.IsingIII.RealTime.Candidate.LastLaw.tube
#check @StressTensor.IsingIII.RealTime.Candidate.place_wick
#check @StressTensor.IsingIII.RealTime.Candidate.LastLaw.reading

#print axioms StressTensor.IsingIII.RealTime.Candidate.prepend
#print axioms StressTensor.IsingIII.RealTime.Candidate.step
#print axioms StressTensor.IsingIII.RealTime.Candidate.mem_iff_step
#print axioms StressTensor.IsingIII.RealTime.Candidate.place
#print axioms StressTensor.IsingIII.RealTime.Candidate.place_last
#print axioms StressTensor.IsingIII.RealTime.Candidate.place_cast
#print axioms StressTensor.IsingIII.RealTime.Candidate.step_place
#print axioms StressTensor.IsingIII.RealTime.Candidate.mem_place_iff
#print axioms StressTensor.IsingIII.RealTime.Candidate.anchor
#print axioms StressTensor.IsingIII.RealTime.Candidate.assemble
#print axioms StressTensor.IsingIII.RealTime.Candidate.assemble_mem
#print axioms StressTensor.IsingIII.RealTime.Candidate.prepend_diff
#print axioms StressTensor.IsingIII.RealTime.Candidate.assemble_diff
#print axioms StressTensor.IsingIII.RealTime.Candidate.move_place
#print axioms StressTensor.IsingIII.RealTime.Candidate.act_place
#print axioms StressTensor.IsingIII.RealTime.Candidate.vary_place
#print axioms StressTensor.IsingIII.RealTime.Candidate.reduceWord
#print axioms StressTensor.IsingIII.RealTime.Candidate.LastLaw
#print axioms StressTensor.IsingIII.RealTime.Candidate.LastLaw.reduce_eq
#print axioms StressTensor.IsingIII.RealTime.Candidate.LastLaw.reduce_holo
#print axioms StressTensor.IsingIII.RealTime.Candidate.along
#print axioms StressTensor.IsingIII.RealTime.Candidate.along_mem
#print axioms StressTensor.IsingIII.RealTime.Candidate.LastLaw.reduce_derivative
#print axioms StressTensor.IsingIII.RealTime.Candidate.LastLaw.tube
#print axioms StressTensor.IsingIII.RealTime.Candidate.place_wick
#print axioms StressTensor.IsingIII.RealTime.Candidate.LastLaw.reading

end StressTensor.IsingIII.RealTime.Candidate
end
