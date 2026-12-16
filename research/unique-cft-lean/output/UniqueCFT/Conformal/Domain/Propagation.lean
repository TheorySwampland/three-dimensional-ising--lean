module

public import UniqueCFT.Conformal.Domain.Frame

/-! Graph approximation of all translates of a vector. An ordinary
upper half-plane extension of each translated vector and a bound on
the modular tails of real translates supply the missing graph traces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E} {P : Resolution M}
variable {W : Frame U} {x : E}

namespace TubeAxis

/-- Hold a preceding translation fixed. -/
def left (T B : TubeAxis E) (b : ℝ) : TubeAxis E where
  act z := (B.act b).comp (T.act z)
  upper x := (T.upper x).map (B.act b) (B.contract (by simp))

/-- Hold a following translation fixed. -/
def right (T B : TubeAxis E) (b : ℝ) : TubeAxis E where
  act z := (T.act z).comp (B.act b)
  upper x := (T.upper _).mono (B.contract (by simp) x)

theorem graph_trace (T : TubeAxis E) (Q : Split P) (L : ComplexAction M)
    (hx : x ∈ U.generatorDomain) (hu : ∀ t : ℝ, PreservesTime U (T.act t))
    (ht : ∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ t ∈ Ioo (-R) R, P.Tail A (T.act t x)) :
    UpperTrace (fun t : ℝ => row M (energy U) (T.act t x)) := by
  apply row_trace Q L (norm_nonneg x) (T.upper x) ht
  have he (t : ℝ) : energy U (T.act t x) = T.act t (energy U x) :=
    ((hu t).preserves_energy hx).2
  simp_rw [he]
  exact (T.upper _).trace

end TubeAxis

namespace Frame.LocalTail

/-- A locally uniform bound on cubes is a locally uniform bound on
each coordinate line, with constants allowed to depend on the line. -/
private theorem lines (ht : W.LocalTail P x) (a b R : ℝ) (hR : 0 < R) :
    ∃ A : ℝ, ∀ t ∈ Ioo (-R) R,
      P.Tail A (W.move t a b x) ∧ P.Tail A (W.move a t b x) ∧ P.Tail A (W.move a b t x) := by
  let S := R + |a| + |b|
  obtain ⟨A, hA⟩ := ht S (by unfold S; positivity)
  have ha : a ∈ Ioo (-S) S := abs_lt.mp (by unfold S; linarith [abs_nonneg b])
  have hb : b ∈ Ioo (-S) S := abs_lt.mp (by unfold S; linarith [abs_nonneg a])
  refine ⟨A, ?_⟩
  intro t ht'
  have hu : t ∈ Ioo (-S) S :=
    abs_lt.mp ((abs_lt.mpr ht').trans_le (by unfold S; linarith [abs_nonneg a, abs_nonneg b]))
  exact ⟨hA t hu a ha b hb, hA a ha t hu b hb, hA a ha b hb t hu⟩

theorem graphApprox (ht : W.LocalTail P x) (Q : Split P) (L : ComplexAction M)
    (hx : x ∈ U.generatorDomain) (ho : W.LocalOrbit L x)
    (a b c : ℝ) : M.GraphApprox (energy U) U.generatorDomain (W.move a b c x) := by
  obtain ⟨a₀, a₁, b₀, b₁, c₀, c₁, h₁, h₂, h₃, hbox⟩ := ho
  refine graphApprox_of_box (F := fun s t u => W.move s t u x) (graphSubmodule P L U) rfl
    (fun s t u => ((W.preserves s t u).preserves_energy hx).1)
    ?_ ?_ ?_ h₁ h₂ h₃ (fun s hs t htu u hu =>
      ⟨ht.differentiable s t u, (L.orbit_iff _).mp (hbox s hs t htu u hu)⟩) a b c
  · intro t u
    apply ((W.first.right W.second t).right W.third u).graph_trace Q L hx
      (fun s => W.preserves s t u)
    intro R hR
    obtain ⟨A, ha⟩ := ht.lines t u R hR
    exact ⟨A, fun s hs => (ha s hs).1⟩
  · intro s u
    apply ((W.second.left W.first s).right W.third u).graph_trace Q L hx
      (fun t => W.preserves s t u)
    intro R hR
    obtain ⟨A, ha⟩ := ht.lines s u R hR
    exact ⟨A, fun t ht' => (ha t ht').2.1⟩
  · intro s t
    apply ((W.third.left W.second t).left W.first s).graph_trace Q L hx
      (fun u => W.preserves s t u)
    intro R hR
    obtain ⟨A, ha⟩ := ht.lines s t R hR
    exact ⟨A, fun u hu => (ha u hu).2.2⟩

end Frame.LocalTail
end UniqueCFT.Diamond.Domain
end
