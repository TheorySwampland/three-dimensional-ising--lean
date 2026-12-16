module

public import UniqueCFT.Entropy.Pulse.Insertion
public import UniqueCFT.Entropy.Pulse.Table

/-!
# Opening a physical pulse table

One-step control at the two cuts implies finite loss at both ends
of every substitution. All interior finiteness then follows by
propagation along the elementary changes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k b : ℝ} {I : Path → ℝ}

def Frames.Insertions (u : Frames N Ω h τ k) (R : ℝ) (I : Path → ℝ) : Prop :=
  Pulse.Insertions Ω (fun p => N.alg (pathArm R h τ k false p)) (N.alg (disk R))
    (fun q => N.alg (pathArm R h τ k true q)) u.op I

variable {u : Frames N Ω h τ k}

theorem Frames.Insertions.openings (x : u.Insertions R I) (hg : Gluing N R h τ k)
    (v : Vacuum Ω) (hl : Local N.alg) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4)
    (hd : (spatialGain Ω).test (N.alg (disk R)))
    (ht : ∀ i w, (spatialGain Ω).test (N.alg (pathArm R h τ k i w)))
    (he : ∀ p i, full N Ω R h τ k p [i] ≠ ⊤) :
    Path.Openings (spatialGain Ω) (fun p q => (full N Ω R h τ k p q).toReal) I := by
  have c := hg.cuts u hl hh hτ hτ' hd ht
  intro p q hp
  exact Pulse.Insertions.openings x c v
    ((c.realizes v).finite_of_singleton (v.chain.cut_chain v.symmetric) he) hp

/-- The only cost inequalities still required are one-step control,
linear cap control and the asymptotic guard. -/
def Costs.of_insertions (x : u.Insertions R I) (hg : Gluing N R h τ k)
    (v : Vacuum Ω) (hl : Local N.alg) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4)
    (hd : (spatialGain Ω).test (N.alg (disk R)))
    (ht : ∀ i w, (spatialGain Ω).test (N.alg (pathArm R h τ k i w)))
    (he : ∃ K : ℝ, 0 ≤ K ∧ ∀ p i,
      full N Ω R h τ k p [i] ≤ ENNReal.ofReal (K * (1 + p.length : ℝ)))
    (hc : ∃ C, Path.LinearCap I C)
    (hf : ∀ m, I (Path.flats m) = 0)
    (hu : limsup (Path.capRate I h) atTop ≤ b) : Costs N Ω R h τ k b where
  signed := I
  openings := by
    obtain ⟨_,_,he⟩ := he
    intro p q hp
    exact x.openings hg v hl hh hτ hτ' hd ht
      (fun p i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he p i)) hp
  extend := he
  coarse := hc
  flat_zero := hf
  guard := hu

end UniqueCFT.Entropy.Pulse
end
