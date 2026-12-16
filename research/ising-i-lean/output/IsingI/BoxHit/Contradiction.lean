module

public import IsingI.BoxHit
public import IsingI.BoxHit.Leg
public import IsingI.Record.Large
import IsingI.Prefix
import IsingI.Correction

/-!
# From marked hits on bubble records to the uniform square-bubble bound

The contradiction is uniform in the terminal scale. Choose the exponential
rates first, then the admissible loss, and only then the record exponent.
The length of the record interval can be chosen after the buffer and both
comparison constants are known.
-/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
open BoxHit

/-- The marked estimate is only needed on dyadic records at a fixed
positive exponent. Its constants may depend on that exponent. -/
theorem uniformBubble_of_eventual_marked (ν : CriticalState)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∃ (R M : ℕ) (A : ℝ), 1 ≤ M ∧ 0 < A ∧
      ∀ r ≥ R, IsBubbleRecord ν δ r → MarkedBound ν r M A) :
    UniformBubble ν := by
  by_contra hfail
  obtain ⟨m, hm, ε, hε, hobstruction⟩ := exists_tent_obstruction ν
  obtain ⟨C₀, h₀, hchain⟩ := exists_large_record_chain ν hfail m hm
  obtain ⟨d, hd, heven, α, C, ρ, hα, hC, hρ, hρ', htail⟩ :=
    IsingI.exists_prefix_tail ν hfail
  obtain ⟨β, B, τ, hβ, _, hB, htau, htau', hpoint, hbox⟩ :=
    exists_common_prefix_tail hd hα hC hρ hρ' htail
  obtain ⟨L, hL, hc⟩ := exists_box_correction hpoint hd hβ hC htau htau' h₀ hε
  obtain ⟨δ, hδ, hδ', hrecord⟩ := hchain d hd L hL
  obtain ⟨R, M, A, hM, hA, hmarked⟩ := h δ hδ hδ'
  obtain ⟨J, hJ, hlong⟩ := hrecord R M hM
  obtain ⟨N₀, hn₀, hcorrect⟩ := hc (A * B) J (mul_pos hA hB) hJ
  obtain ⟨r, t, N, hr, hrR, hrec, hMt, _, hN, hslow, hslide, hterminal⟩ := hlong N₀
  have hthin := hbox r M hr hM A hA (hmarked r hrR hrec)
  have hcheap := hcorrect r M t N hr hM hMt hN hthin hslide hterminal
  have ht := (Nat.mul_pos hM hr).trans_le hMt
  have hs := rad_pos (by omega : 0 < d) ht N 0
  have hparity : Even (rad d t N 0) := rad_zero_even heven (hn₀.trans_le hN)
  exact hobstruction _ hs hparity hslow hcheap

/-- In particular, a marked comparison on all records suffices. -/
theorem uniformBubble_of_marked (ν : CriticalState)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∃ (M : ℕ) (A : ℝ), 1 ≤ M ∧ 0 < A ∧
      ∀ r : ℕ, IsBubbleRecord ν δ r → MarkedBound ν r M A) :
    UniformBubble ν := by
  apply uniformBubble_of_eventual_marked
  intro δ hδ hδ'
  obtain ⟨M, A, hM, hA, hh⟩ := h δ hδ hδ'
  exact ⟨0, M, A, hM, hA, fun r _ => hh r⟩

/-- Three bounds on finite free graphs suffice. The first concerns an
intact buffer, the second any surviving domain, and the third an ordinary
double-vacuum component meeting the buffer. -/
theorem uniformBubble_of_finite_hits (ν : CriticalState)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∃ (b M : ℕ) (A D C : ℝ),
      4*b + 1 ≤ M ∧ 0 < A ∧ 0 ≤ D ∧ 0 ≤ C ∧
      ∀ r : ℕ, IsBubbleRecord ν δ r →
        GoodFold ν r b M A ∧ RoughFold ν r M D ∧ BufferHit ν r b M C) :
    UniformBubble ν := by
  apply uniformBubble_of_marked
  intro δ hδ hδ'
  obtain ⟨b, M, A, D, C, hM, hA, hD, hC, hit⟩ := h δ hδ hδ'
  refine ⟨M, A + D * C, by omega, by positivity, ?_⟩
  intro r hr
  obtain ⟨hg, hd, hb⟩ := hit r hr
  exact markedBound_of_finite hr.pos hM hA.le hD hC hg hd hb

/-- A record-wise arm bound, the two wiring estimates and the two
finite-current comparisons imply the uniform bubble inequality. -/
theorem uniformBubble_of_legs (ν : CriticalState)
    (hw : ∀ δ : ℝ, 0 < δ → WiredRecordBound ν δ)
    (hs : LegBound ν WireBound.mag WireBound.wire)
    (ho : OrdinaryComparison WireBound.mag) (hf : FoldHitComparison WireBound.wire) :
    UniformBubble ν :=
  uniformBubble_of_eventual_marked ν (fun δ hδ _ => marked_of_legs (hw δ hδ) hs ho hf)

/-- A bound on successive wired depth increments supplies the required
record-wise arm estimate at every positive record exponent. -/
theorem uniformBubble_of_layer (ν : CriticalState) (hw : WiredLayerBound ν)
    (hs : LegBound ν WireBound.mag WireBound.wire)
    (ho : OrdinaryComparison WireBound.mag) (hf : FoldHitComparison WireBound.wire) :
    UniformBubble ν :=
  uniformBubble_of_legs ν (fun _ hδ => hw.recordBound hδ) hs ho hf

end IsingI
end
