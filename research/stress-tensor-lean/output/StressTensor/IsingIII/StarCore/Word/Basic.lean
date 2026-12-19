module

public import StressTensor.IsingIII.RealTime.Schur.Approximation

/-! A word is a list of complex graph relations. Its natural product
domain consists of vectors for which the successive graph steps exist.
The adjoint word reverses the order and uses the Hilbert adjoint relation
at every step, even when the original graph is not symmetric. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The adjoint relation, with no density or symmetry requirement on the
original graph. It can be multivalued when the domain is not dense. -/
def adjointGraph (G : Submodule ℂ (Double.Space E)) : Submodule ℂ (Double.Space E) where
  carrier := {v | ∀ z ∈ G, ⟪z.snd, v.fst⟫_ℂ = ⟪z.fst, v.snd⟫_ℂ}
  zero_mem' := by
    intro z _
    change ⟪z.snd, (0 : E)⟫_ℂ = ⟪z.fst, (0 : E)⟫_ℂ
    rw [inner_zero_right, inner_zero_right]
  add_mem' := by
    intro v w hv hw z hz
    change ⟪z.snd, v.fst + w.fst⟫_ℂ = ⟪z.fst, v.snd + w.snd⟫_ℂ
    rw [inner_add_right, inner_add_right, hv z hz, hw z hz]
  smul_mem' := by
    intro c v hv z hz
    change ⟪z.snd, c • v.fst⟫_ℂ = ⟪z.fst, c • v.snd⟫_ℂ
    rw [inner_smul_right, inner_smul_right, hv z hz]

/-- Original operators act on the input from right to left. -/
def Acts : List (Submodule ℂ (Double.Space E)) → E → E → Prop
  | [], x, y => x = y
  | G :: u, x, y => ∃ z, Acts u x z ∧ Double.pair z y ∈ G

/-- Adjoint operators act on the input from left to right. -/
def ActsStar : List (Submodule ℂ (Double.Space E)) → E → E → Prop
  | [], x, y => x = y
  | G :: u, x, y => ∃ z, Double.pair x z ∈ adjointGraph G ∧ ActsStar u z y

variable {G : Submodule ℂ (Double.Space E)} {u v : List (Submodule ℂ (Double.Space E))}
    {x y z : E}

theorem pair_mem_adjointGraph :
    Double.pair x y ∈ adjointGraph G ↔
      ∀ a b : E, Double.pair a b ∈ G → ⟪b, x⟫_ℂ = ⟪a, y⟫_ℂ := by
  constructor
  · exact fun h a b hab => h (Double.pair a b) hab
  · exact fun h w hw => h w.fst w.snd hw

@[simp] theorem acts_nil : Acts [] x y ↔ x = y := Iff.rfl

@[simp] theorem actsStar_nil : ActsStar [] x y ↔ x = y := Iff.rfl

theorem acts_cons : Acts (G :: u) x y ↔ ∃ z, Acts u x z ∧ Double.pair z y ∈ G := Iff.rfl

theorem actsStar_cons :
    ActsStar (G :: u) x y ↔ ∃ z, Double.pair x z ∈ adjointGraph G ∧ ActsStar u z y := Iff.rfl

@[simp] theorem acts_singleton : Acts [G] x y ↔ Double.pair x y ∈ G := by
  simp [acts_cons]

@[simp] theorem actsStar_singleton : ActsStar [G] x y ↔ Double.pair x y ∈ adjointGraph G := by
  simp [actsStar_cons]

/-- Split at the intermediate vector, retaining the order of multiplication. -/
theorem acts_append : Acts (u ++ v) x y ↔ ∃ z, Acts v x z ∧ Acts u z y := by
  induction u generalizing y with
  | nil => simp
  | cons G u ih =>
    simp only [List.cons_append, acts_cons, ih]
    constructor
    · rintro ⟨w, ⟨t, h₁, h₂⟩, h₃⟩
      exact ⟨t, h₁, w, h₂, h₃⟩
    · rintro ⟨t, h₁, w, h₂, h₃⟩
      exact ⟨w, ⟨t, h₁, h₂⟩, h₃⟩

theorem actsStar_append : ActsStar (u ++ v) x y ↔ ∃ z, ActsStar u x z ∧ ActsStar v z y := by
  induction u generalizing x with
  | nil => simp
  | cons G u ih =>
    simp only [List.cons_append, actsStar_cons, ih]
    constructor
    · rintro ⟨w, h₁, t, h₂, h₃⟩
      exact ⟨t, ⟨w, h₁, h₂⟩, h₃⟩
    · rintro ⟨t, ⟨w, h₁, h₂⟩, h₃⟩
      exact ⟨w, h₁, t, h₂, h₃⟩

theorem Acts.append (hu : Acts u z y) (hv : Acts v x z) : Acts (u ++ v) x y :=
  acts_append.mpr ⟨z, hv, hu⟩

theorem ActsStar.append (hu : ActsStar u x z) (hv : ActsStar v z y) : ActsStar (u ++ v) x y :=
  actsStar_append.mpr ⟨z, hu, hv⟩

/-- Equivalently, the ordinary action of the reversed list of adjoint graphs. -/
theorem actsStar_iff_reverse : ActsStar u x y ↔ Acts (u.reverse.map adjointGraph) x y := by
  induction u generalizing x with
  | nil => simp
  | cons G u ih =>
    simp only [actsStar_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      acts_append, acts_singleton, ih]

/-- Successive adjoint steps transfer the entire word across the inner product. -/
theorem Acts.pair {a b : E} (hu : Acts u a b) (hs : ActsStar u x y) :
    ⟪b, x⟫_ℂ = ⟪a, y⟫_ℂ := by
  induction u generalizing b x with
  | nil =>
    rw [acts_nil] at hu
    rw [actsStar_nil] at hs
    rw [hu, hs]
  | cons G u ih =>
    obtain ⟨w, hw, hwb⟩ := acts_cons.mp hu
    obtain ⟨t, hxt, ht⟩ := actsStar_cons.mp hs
    exact (pair_mem_adjointGraph.mp hxt w b hwb).trans (ih hw ht)

end StressTensor.IsingIII.StarCore
end
