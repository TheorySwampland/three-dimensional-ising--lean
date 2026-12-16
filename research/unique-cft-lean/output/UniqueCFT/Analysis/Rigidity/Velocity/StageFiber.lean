module

public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedStage

/-! At a given configuration the velocities available to one more
point form a compact convex set. A two-point extension of the
configuration supplies two simultaneous members of these sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}

def adjoinPoint (p : ι → E) (y : E) : ι ⊕ Unit → E :=
  Sum.elim p (fun _ => y)

def stageFiber (S : Set E) (G : Rule.{0} E) (k : ℕ) (p V : ι → E) (y : E) : Set E :=
  {v | adjoinPoint V v ∈ stage Bool S G k (adjoinPoint p y)}

variable {S : Set E} {G : Rule.{0} E} {k : ℕ} {p V : ι → E} {y z : E}

theorem stageFiber_convex (S : Set E) (G : Rule.{0} E) (k : ℕ) (p V : ι → E) (y : E) :
    Convex ℝ (stageFiber S G k p V y) := by
  intro v hv w hw a b ha hb hab
  change adjoinPoint V (a • v+b • w) ∈ stage Bool S G k (adjoinPoint p y)
  rw [show adjoinPoint V (a • v+b • w) =
      a • adjoinPoint V v + b • adjoinPoint V w by
    funext i
    cases i with
    | inl i =>
      change V i = a • V i + b • V i
      rw [← add_smul,hab,one_smul]
    | inr => rfl]
  exact stage_convex (adjoinPoint p y) hv hw ha hb hab

theorem stageFiber_compact (S : Set E) (G : Rule.{0} E) (k : ℕ) (p V : ι → E) (y : E) :
    IsCompact (stageFiber S G k p V y) := by
  let T := stage Bool S G k (adjoinPoint p y) ∩ {W | basePart W = V}
  have hT : IsCompact T := (stage_compact _).inter_right
    (isClosed_eq basePart_continuous continuous_const)
  have he : stageFiber S G k p V y =
      (fun W : ι ⊕ Unit → E => W (.inr ())) '' T := by
    ext v
    constructor
    · exact fun hv => ⟨adjoinPoint V v,⟨hv,rfl⟩,rfl⟩
    rintro ⟨W,⟨hW,hV⟩,rfl⟩
    have hh : adjoinPoint V (W (.inr ())) = W := by
      funext i
      cases i with
      | inl i => exact (congrFun hV i).symm
      | inr j => cases j; rfl
    exact (show adjoinPoint V (W (.inr ())) ∈ stage Bool S G k (adjoinPoint p y) by
      rw [hh]; exact hW)
  rw [he]
  exact hT.image (continuous_apply _)

theorem stageFiber_restrict {q W : Bool → E}
    (h : Sum.elim V W ∈ stage Bool S G k (Sum.elim p q)) (j : Bool) :
    W j ∈ stageFiber S G k p V (q j) := by
  let e := Sum.map (id : ι → ι) (fun _ : Unit => j)
  have he (p : ι → E) (q : Bool → E) : Sum.elim p q ∘ e = adjoinPoint p (q j) := by
    funext i
    cases i <;> rfl
  have hv := stage_restrict h e
  rw [he,he] at hv
  exact hv

theorem stageFiber_pair (h : V ∈ stage Bool S G (k+1) p) (hy : y ∈ S) (hz : z ∈ S) :
    ∃ v ∈ stageFiber S G k p V y, ∃ w ∈ stageFiber S G k p V z,
      Sum.elim V (fun j : Bool => if j then w else v) ∈
        G.configs (Sum.elim p (fun j : Bool => if j then z else y)) := by
  let q (j : Bool) := if j then z else y
  have hq : ∀ j, q j ∈ S := by rintro (_|_); exact hy; exact hz
  obtain ⟨W,hW⟩ := (stage_iff.mp h).2 q hq
  refine ⟨W false,stageFiber_restrict hW false,W true,stageFiber_restrict hW true,?_⟩
  rw [show (fun j : Bool => if j then W true else W false) = W by
    funext j; cases j <;> rfl]
  exact stage_start hW

end UniqueCFT.Rigidity.Velocity
end
