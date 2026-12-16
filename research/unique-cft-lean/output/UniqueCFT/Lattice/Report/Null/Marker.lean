module

public import UniqueCFT.Lattice.Report.Null.Ring

/-! A radial mode with a reduced inverse, and its deformation over
a real algebra with nilpotent augmentation ideal. The invisible
subspace is allowed to move with the deformation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

structure Mode (A E N H : Type) [CommRing A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H] where
  value : A
  r : E →ₗ[A] E
  m : E →ₗ[A] H
  U : H →ₗ[A] E
  G : E →ₗ[A] E
  incl : N →ₗ[A] E
  proj : E →ₗ[A] N
  retract : ∀ n, proj (incl n) = n
  kill : ∀ n, m (incl n) = 0
  preserve : ∀ n, G (incl n) ∈ LinearMap.range incl
  eigen : ∀ x, m (r x) = value • m x
  section_eq : ∀ y, m (U y) = y
  reduced : ∀ x, m (G x) = 0
  mark : ∀ y, r (U y) - value • U y ∈ LinearMap.range incl
  left : ∀ x, G (r x - value • x) - (x - U (m x)) ∈ LinearMap.range incl
  right : ∀ x, r (G x) - value • G x - (x - U (m x)) ∈ LinearMap.range incl

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]

structure System (B : Base A) (D : Mode A E N H) where
  R : E →ₗ[A] E
  σ : N →ₗ[A] E
  near : B.Small 1 (R - D.r)
  lift : B.Small 1 (σ - D.incl)
  invariant : ∀ n, R (σ n) ∈ LinearMap.range σ

variable {B : Base A} {D : Mode A E N H}

structure Readout (P : System B D) where
  L : E →ₗ[A] H
  C : H →ₗ[A] H
  Lbase : B.Small 1 (L - D.m)
  Cbase : B.Small 1 (C - D.value • LinearMap.id)
  Lσ : ∀ n, L (P.σ n) = 0
  LR : ∀ x, L (P.R x) = C (L x)

structure Marker (P : System B D) extends Readout P where
  M : H →ₗ[A] E
  Mbase : B.Small 1 (M - D.U)
  LM : ∀ y, L (M y) = y
  RM : ∀ y, P.R (M y) - M (C y) ∈ LinearMap.range P.σ

/-- A class of admissible readouts. One may impose continuity and
extend errors using Hahn–Banach, or allow all linear maps. -/
structure Regular (P : System B D) where
  good : (E →ₗ[A] H) → Prop
  base : good D.m
  sub : ∀ {L J}, good L → good J → good (L-J)
  forward : ∀ {L}, good L → good (L.comp P.R)
  inverse : ∀ {L}, good L → good (L.comp D.G)
  matrix : ∀ {L}, good L → ∀ C : H →ₗ[A] H, good (C.comp L)
  extend : ∀ {k : ℕ} {L}, good L → B.Small k (L.comp P.σ) →
    ∃ J : E →ₗ[A] H, good J ∧ B.Small k J ∧ ∀ n, J (D.incl n) = L (P.σ n)

def System.unrestricted (P : System B D) : Regular P where
  good _ := True
  base := trivial
  sub _ _ := trivial
  forward _ := trivial
  inverse _ := trivial
  matrix _ _ := trivial
  extend := by
    intro k L _ h
    exact ⟨(L.comp P.σ).comp D.proj,trivial,h.pre _,fun n => by
      rw [LinearMap.comp_apply,D.retract,LinearMap.comp_apply]⟩

omit [Algebra ℝ A] in
theorem Mode.retract_range (D : Mode A E N H) {x : E} (hx : x ∈ LinearMap.range D.incl) :
    D.incl (D.proj x) = x := by
  obtain ⟨n,rfl⟩ := hx
  rw [D.retract]

end UniqueCFT.Report.Null
end
