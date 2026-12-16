module

public import IsingI.Buffer
public import IsingI.Marked.Geometry
public import IsingI.Wired
public import IsingI.WireBound.Field
import IsingI.Wired.Density

/-!
# Record-wise marked bounds from the two wiring estimates

A single buffer covers the domain required for folded hits and the larger
ordinary-domain comparison. The minimum admissible radius is chosen only
after the arm constant has been fixed.
-/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open WireBound

/-- The single-box magnetization and the two-box correlation have a common
comparison scale, uniformly over finite wire strengths. -/
def LegBound (ν : CriticalState) (m : ℝ → Magnetization) (g : ℝ → Pairing) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ (b R : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
    ∀ r ≥ R, wiredArm r ≤ K * Real.sqrt (density ν r) →
      ∀ t : ℝ, 0 ≤ t → SingleLeg ν (m t) r b C ∧ DoubleLeg ν (g t) r b C

/-- Uniformity in the wire strength allows the same estimate to be used
for every residual domain of a marked experiment. -/
theorem marked_of_legs {ν : CriticalState} {m : ℝ → Magnetization} {g : ℝ → Pairing}
    {δ : ℝ} (hw : WiredRecordBound ν δ) (hs : LegBound ν m g)
    (ho : OrdinaryComparison m) (hf : FoldHitComparison g) :
    ∃ (R M : ℕ) (A : ℝ), 1 ≤ M ∧ 0 < A ∧
      ∀ r ≥ R, IsBubbleRecord ν δ r → MarkedBound ν r M A := by
  obtain ⟨K, hK, harm⟩ := hw.densityBound
  obtain ⟨b, R, C, hb, hC, hleg⟩ := hs K hK
  obtain ⟨D, hD, hbuf⟩ := exists_bufferHit ν ho b b hb hC
  refine ⟨R, 4*b + 1, C + (216*C) * D, by omega, by positivity, ?_⟩
  intro r hr hrec
  have h := hleg r hr (harm r hrec)
  have hB := hbuf r (4*b + 1) hrec.pos (by omega) (fun t ht => (h t ht).1)
  obtain ⟨hg, hd⟩ := foldBounds_of_doubleLeg hf hrec.pos hb
    (le_refl (4*b + 1)) hC.le (fun t ht => (h t ht).2)
  exact markedBound_of_finite hrec.pos le_rfl hC.le (by positivity) hD.le hg hd hB

end IsingI.BoxHit
end
