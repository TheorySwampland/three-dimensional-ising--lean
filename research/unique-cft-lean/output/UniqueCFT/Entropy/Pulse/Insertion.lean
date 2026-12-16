module

public import UniqueCFT.Entropy.Pulse.Approximation
public import UniqueCFT.Entropy.Pulse.Reading
public import UniqueCFT.Entropy.Pulse.Rebase

/-!
# Two insertions in the same exterior

The profiles accessible by altering a fixed segment need not include
the globally flat profile. Only their relative signed cost is needed.
The initial disk motion may differ between the two completions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {L R : Path → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {u : Path → Motion H} {I : Path → ℝ}
    {ι κ : Type*} [Preorder ι] [Preorder κ] {s : RailFamily Ω ι} {t : RailFamily Ω κ}
    {a : Placement s} {b : Placement t} {p q l r l' r' : Path}

structure Insertion (a : Placement s) (L : Path → VonNeumannAlgebra H)
    (D : VonNeumannAlgebra H) (R : Path → VonNeumannAlgebra H) (u : Path → Motion H)
    (I : Path → ℝ) (l p q r : Path) (i j : ι) : Prop where
  located : ∃ m, Located a L D R u l p r i m ∧ Located a L D R u l q r j m
  correction : I (l++q++r) = s.signed i j + I (l++p++r)

theorem Insertion.readings {i j : ι} (h : Insertion a L D R u I l p q r i j)
    (c : Cuts Ω L D R u) (v : Vacuum Ω)
    (hf : ∀ x y, (spatialGain Ω).info (L x) D (R y) ≠ ⊤) :
    a.loss i ≠ ⊤ ∧ a.loss j ≠ ⊤ ∧
    (a.reading i i).shift (I (l++p++r)) = Path.placement
      (fun x y => ((spatialGain Ω).info (L x) D (R y)).toReal) I l p r ∧
    (a.reading i j).shift (I (l++p++r)) = Path.placement
      (fun x y => ((spatialGain Ω).info (L x) D (R y)).toReal) I l q r := by
  obtain ⟨m,hi,hj⟩ := h.located
  simp only [Reading.shift, Placement.reading, Path.placement, hi.loss c v, hj.loss c v,
    ENNReal.toReal_add (hf _ _) (hf _ _), s.signed_self, zero_add, h.correction]
  exact ⟨ENNReal.add_ne_top.mpr ⟨hf _ _,hf _ _⟩, ENNReal.add_ne_top.mpr ⟨hf _ _,hf _ _⟩,
    trivial, trivial⟩

theorem Insertion.approximates {i j : ι × κ}
    (h : Insertion a L D R u I l p q r i.1 j.1)
    (h' : Insertion b L D R u I l' p q r' i.2 j.2)
    (e : LocalAlterations a b i j) (c : Cuts Ω L D R u) (v : Vacuum Ω)
    (hf : ∀ x y, (spatialGain Ω).info (L x) D (R y) ≠ ⊤) :
    let d := fun x y => ((spatialGain Ω).info (L x) D (R y)).toReal
    Approximates (spatialGain Ω) (Path.placement d I l p r, Path.placement d I l' p r')
      (Path.placement d I l q r, Path.placement d I l' q r') := by
  obtain ⟨hi,hj,ei,ej⟩ := h.readings c v hf
  obtain ⟨hi',hj',ei',ej'⟩ := h'.readings c v hf
  have he := (e.approximates v i ⟨hi,hi'⟩ ⟨hj,hj'⟩).shift (I (l++p++r), I (l'++p++r'))
  simp only [shiftPair, measured, ei, ej, ei', ej'] at he
  exact he

/-- Independent profiles for each completion. Their elementary moves
are synchronized, while their total lengths and reference costs are free. -/
def Insertions (Ω : H) (L : Path → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (R : Path → VonNeumannAlgebra H) (u : Path → Motion H) (I : Path → ℝ) : Prop :=
  ∀ {p q : Path}, Path.endpoint p = Path.endpoint q → ∀ l r l' r' : Path,
    Path.Straight (l++p++r) → Path.Straight (l'++p++r') →
    ∃ (A B : Type) (_ : Preorder A) (_ : Preorder B)
      (s : RailFamily Ω A) (t : RailFamily Ω B) (a : Placement s) (b : Placement t)
      (i j : A × B),
      Insertion a L D R u I l p q r i.1 j.1 ∧
      Insertion b L D R u I l' p q r' i.2 j.2 ∧ LocalAlterations a b i j

theorem Insertions.openings (h : Insertions Ω L D R u I) (c : Cuts Ω L D R u)
    (v : Vacuum Ω) (hf : ∀ x y, (spatialGain Ω).info (L x) D (R y) ≠ ⊤) :
    Path.Openings (spatialGain Ω)
      (fun x y => ((spatialGain Ω).info (L x) D (R y)).toReal) I := by
  intro p q he l r l' r' hl hl'
  obtain ⟨A,B,_,_,s,t,a,b,i,j,h₁,h₂,ha⟩ := h he l r l' r' hl hl'
  exact h₁.approximates h₂ ha c v hf

end UniqueCFT.Entropy.Pulse
end
