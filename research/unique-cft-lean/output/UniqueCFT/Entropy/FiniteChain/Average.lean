module

public import UniqueCFT.Entropy.FiniteChain.Transport
public import UniqueCFT.Entropy.FiniteChain.Fusion

/-! The three states for a finite-side chain. Each matrix average is
realized by enlarging the family of sample vectors. Both of the last
two states are tracial on the matrix factor averaged at the first step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B N : VonNeumannAlgebra H} {m n : ℕ}

/-- Conditions for the transport between the last two rows. Only
forward inclusions of the supports are required. -/
structure Averaged (r : Panel H) (N : VonNeumannAlgebra H) (f : Chart B n) : Prop where
  size : n ≠ 0
  sub : B ≤ N
  first : (r.row 0).support ≤ (r.row 1).support
  second : (r.row 1).support ≤ (r.row 2).support
  mean : (r.row 1).form = f.average (r.row 0).form
  last : ∃ ρ : Form H, (r.row 2).form = f.average ρ
  stable : ∀ i : Fin 3, i = 1 ∨ i = 2 → ∀ a b : Fin n, ∀ k,
    f.unit a b ((r.row i).vector k) ∈ (r.row i).support

/-- Realize the state and its successive normalized averages. -/
theorem exists_averaged (Ω : H) (e : Chart A m) (f : Chart B n)
    (hm : m ≠ 0) (hn : n ≠ 0) (hb : B ≤ N) (hab : Apart A B) :
    ∃ r : Panel H, Averaged r N f ∧ (r.row 0).form = expect Ω ∧
      (r.row 1).form = f.average (expect Ω) ∧
      (r.row 2).form = e.average (f.average (expect Ω)) := by
  let s := Sample.pure Ω
  let t := s.expand f hn
  let u := t.expand e hm
  let r : Panel H := ⟨![s,t,u]⟩
  have h₀ : (r.row 0).form = expect Ω := Sample.pure_form Ω
  have h₁ : (r.row 1).form = f.average (r.row 0).form := s.expand_form f hn
  have h₂ : (r.row 2).form = e.average (r.row 1).form := t.expand_form e hm
  refine ⟨r, ⟨hn, hb, s.support_le f hn, t.support_le e hm, h₁,
    ⟨e.average (r.row 0).form, ?_⟩, ?_⟩, h₀, ?_, ?_⟩
  · rw [h₂, h₁, e.average_commutes f hab]
  · rintro i (rfl|rfl)
    · exact s.stable_expand f hn
    · exact s.stable_commuting f hn e hm hab.symm
  · rw [h₁, h₀]
  · rw [h₂, h₁, h₀]

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
