module

public import UniqueCFT.Analysis.Rigidity.Velocity.Thin

/-! Compact convexity survives repeated imposition of the angular
constraints, including at a pair of coinciding points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C ε : ℝ} {S : Set E} {K : E → Set E}

theorem parallel_partner (h : ∀ x, IsCompact (K x)) (x y : E) :
    IsCompact {u ∈ K x | ∃ v ∈ K y, parallel C ε x y u v} := by
  have he : {u ∈ K x | ∃ v ∈ K y, parallel C ε x y u v} =
      Prod.fst '' ((K x ×ˢ K y) ∩ {p : E × E | parallel C ε x y p.1 p.2}) := by
    ext u
    constructor
    · rintro ⟨hu,v,hv,hl⟩
      exact ⟨(u,v),⟨⟨hu,hv⟩,hl⟩,rfl⟩
    rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hl⟩,rfl⟩
    exact ⟨hu,v,hv,hl⟩
  rw [he]
  exact (((h x).prod (h y)).inter_right (parallel_closed C ε x y)).image continuous_fst

theorem thin_compact (h : ∀ x, IsCompact (K x)) (k : ℕ) (x : E) :
    IsCompact (thin S C ε k K x) := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    let W := thin S C ε k K
    have he : thin S C ε (k+1) K x =
        W x ∩ ⋂ y : S, {u ∈ W x | ∃ v ∈ W y, parallel C ε x y u v} := by
      ext u
      exact ⟨fun hu => ⟨hu.1,mem_iInter.mpr fun y => ⟨hu.1,hu.2 y y.property⟩⟩,
        fun hu => ⟨hu.1,fun y hy => (mem_iInter.mp hu.2 ⟨y,hy⟩).2⟩⟩
    rw [he]
    exact (ih x).inter_right (isClosed_iInter fun _ => (parallel_partner ih _ _).isClosed)

theorem thin_convex (h : ∀ x, Convex ℝ (K x)) (k : ℕ) (x : E) :
    Convex ℝ (thin S C ε k K x) := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    intro u hu v hv a b ha hb he
    refine ⟨ih x hu.1 hv.1 ha hb he,fun y hy => ?_⟩
    obtain ⟨u',hu',hh⟩ := hu.2 y hy
    obtain ⟨v',hv',hk⟩ := hv.2 y hy
    exact ⟨_,ih y hu' hv' ha hb he,hh.mix hk ha hb he⟩

end UniqueCFT.Rigidity.Velocity
end
