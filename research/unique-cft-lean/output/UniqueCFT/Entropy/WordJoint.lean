module

public import UniqueCFT.Entropy.WordDiagonal
public import UniqueCFT.Entropy.WordProduct
public import UniqueCFT.Entropy.WordRecovery
import Mathlib.Tactic.Linarith

/-!
# Independent matrix exhaustions of commuting algebras

The tensor chart, finite-vector density and a bounded diagonal selection
give a matrix exhaustion of the join. Thus the transfer of a single fixed
test along ordinary sequences suffices for both inclusion chain rules.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : ℕ → VonNeumannAlgebra H} {X Y : VonNeumannAlgebra H} {Ω : H}

theorem Matrices.product [SeparableSpace H] [Nontrivial H]
    (hs : Matrices atTop S X) (ht : Matrices atTop T Y) (hxy : Apart X Y) :
    Matrices atTop (fun p : ℕ × ℕ => join (S p.1) (T p.2)) (join X Y) := by
  have hf : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    exact (eventually_ge_atTop (n,0)).mono fun _ h => h.1
  have hg : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    exact (eventually_ge_atTop (0,n)).mono fun _ h => h.2
  refine Matrices.of_sequences hf ?_ ?_ ?_
  · intro p
    exact (hs.factor p.1).join_factor (ht.factor p.2)
      (hxy.mono (hs.subset p.1) (ht.subset p.2))
  · exact fun p => join_mono (hs.subset p.1) (ht.subset p.2)
  · intro r hr
    exact (hs.comp (hf.comp hr)).generated_join (ht.comp (hg.comp hr))

/-- Single-sequence transfer of fixed finite-side tests. -/
def SequenceTransfer (Ω : H) : Prop :=
  ∀ {S : ℕ → VonNeumannAlgebra H} {X}, Matrices atTop S X → Transfers Ω atTop S X

/-- Testing on a sequence which violates a strict lower bound reduces the
countably generated case to the ordinary sequential one. -/
theorem SequenceTransfer.transfer {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {U : ι → VonNeumannAlgebra H} (h : SequenceTransfer Ω) (hu : Matrices l U X) :
    Transfers Ω l U X := by
  intro A P Q ha hax hpq hq
  let b (n : ι) := mutualInfo Ω A P + (mutualInfo Ω (U n) Q - mutualInfo Ω (U n) P)
  have hl : ∀ r : ℝ, r < mutualInfo Ω A Q → ∀ᶠ n in l, r < b n := by
    intro r hr
    by_contra he
    obtain ⟨s, hs, hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
    obtain ⟨f, g, h₁, h₂, h₃⟩ := h (hu.comp hs) ha hax hpq hq
    have ht := (h₂.sub h₁).const_add (mutualInfo Ω A P)
    rw [add_sub_cancel] at ht
    obtain ⟨n, hn, hd⟩ := ((ht.eventually_const_lt hr).and h₃).exists
    exact hbad n (hn.trans_le (add_le_add le_rfl hd))
  refine ⟨fun _ => mutualInfo Ω A P, fun n => min (mutualInfo Ω A Q) (b n),
    tendsto_const_nhds, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun r hr => (hl r hr).mono fun _ hn => lt_min hr hn
  · exact fun _ hr => Eventually.of_forall fun _ => (min_le_left _ _).trans_lt hr
  · exact Eventually.of_forall fun n => sub_le_iff_le_add.mpr
      ((min_le_right _ (b n)).trans_eq (add_comm _ _))

theorem SequenceTransfer.recovery [SeparableSpace H] (h : SequenceTransfer Ω)
    (hΩ : ‖Ω‖ = 1) : Recovery Ω := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  refine ⟨h, ?_⟩
  intro S T X Y hs ht hxy
  have hp := hs.product ht hxy
  exact ⟨hp, SequenceTransfer.transfer h hp⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
