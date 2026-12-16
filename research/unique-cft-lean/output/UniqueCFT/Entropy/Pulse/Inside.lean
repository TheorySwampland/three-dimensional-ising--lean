module

public import UniqueCFT.Geometry.Pulse.Inside
public import UniqueCFT.Entropy.Pulse.Moving
public import UniqueCFT.Entropy.Pulse.Exhaustion

/-! The actual interior matrix tests at the limiting disk can be read
on the moving arms. The length converges independently of whether the
chosen integer step counts round the target up or down. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {V : Set Point} {R L τ k : ℝ} {h t : ℕ → ℝ}

/-- A bounded strong-star approximation whose individual factors each
fit inside some compact subset of the measured region. -/
structure CompactTests (N : Net H) (V : Set Point) where
  seq : ℕ → VonNeumannAlgebra H
  matrices : Matrices atTop seq (N.alg V)
  support : ∀ i, ∃ K : Set Point, IsCompact K ∧ K ⊆ V ∧ seq i ≤ N.alg K

theorem CompactTests.eventually_le {U : ℕ → Set Point} (a : CompactTests N V)
    (hi : ∀ K, IsCompact K → K ⊆ V → ∀ᶠ n in atTop, K ⊆ U n) (i : ℕ) :
    ∀ᶠ n in atTop, a.seq i ≤ N.alg (U n) := by
  obtain ⟨K,hK,hV,hA⟩ := a.support i
  exact (hi K hK hV).mono fun _ h => hA.trans (N.mono h)

/-- One geometric inclusion suffices on both sides. No nesting of
the actual pulse arms is assumed. -/
def inside (hl : Local N.alg)
    (hf : info N Ω R L (fun a => mean τ k * a) (fun a => mean τ k * a^2) ≠ ⊤)
    (a : ∀ i, CompactTests N (constantArm R L (mean τ k) i))
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2)
    (hh : Tendsto h atTop (𝓝[>] 0)) (ht : Tendsto t atTop (𝓝 L))
    {s : ℕ → Contact Ω (N.alg (disk R))}
    (hs : ∀ᶠ n in atTop, (s n).left = N.alg (pulseArm R (t n) (h n) τ k false) ∧
      (s n).right = N.alg (pulseArm R (t n) (h n) τ k true)) :
    (contact hl hf).Inside s where
  A := (a false).seq
  B := (a true).seq
  left := (a false).matrices
  right := (a true).matrices
  eventually_left i := by
    have he := (a false).eventually_le (U := fun n => pulseArm R (t n) (h n) τ k false)
      (fun _ => compact_inside hτ hτ' hh ht) i
    exact (he.and hs).mono fun _ hn => hn.1.trans_eq hn.2.1.symm
  eventually_right j := by
    have he := (a true).eventually_le (U := fun n => pulseArm R (t n) (h n) τ k true)
      (fun _ => compact_inside hτ hτ' hh ht) j
    exact (he.and hs).mono fun _ hn => hn.1.trans_eq hn.2.2.symm

end UniqueCFT.Entropy.Pulse
end
